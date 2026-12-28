import Erdos470.StepCost53h0
import Erdos470.StepCost53h21b
import Erdos470.StepCost53h21c
import Erdos470.StepCost53h21d
import Erdos470.StepCost53h4
import Mathlib.Tactic

namespace Erdos470





open Finset

set_option maxHeartbeats 6400000 in
theorem w19gapB_nq_18 {M q D : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaB M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hqmem : q ∈ w12QsB)
    (hqD : ¬ q ∣ D) (hS : D.primeFactors = ({11, 19, 23} : Finset ℕ)) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDM : D ∣ M := by
    have hcop : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
    exact hcop.dvd_of_dvd_mul_right hDdvdMq
  have hR0val : (3 * 3 * 3 * 17 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((3 * 3 * 3 * 17 : ℕ)).primeFactors = ({3, 17} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 3 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 17 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 3, 9, 17, 27, 51, 153, 459} ⊆ ((3 * 3 * 3 * 17 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (3 * 3 * 3 * 17 : ℕ) ∣ M / D := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hDM) hD0).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hDM]
    show ((3 * 3 * 3 * 17 : ℕ)).factorization p ≤ M.factorization p - D.factorization p
    by_cases hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((3 * 3 * 3 * 17 : ℕ)).factorization 3 = 3 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 3 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 3 ≤ M.factorization 3 := (le_trans (by norm_num) (w20_betaB_min3 hβ))
        omega
      · have h1 : ((3 * 3 * 3 * 17 : ℕ)).factorization 11 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((3 * 3 * 3 * 17 : ℕ)).factorization 17 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 17 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 17 := (w20_betaB_min17 hβ)
        omega
      · have h1 : ((3 * 3 * 3 * 17 : ℕ)).factorization 19 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((3 * 3 * 3 * 17 : ℕ)).factorization 23 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have hp19 : p ≠ 19 := by intro h; subst h; exact hpPV (by decide)
      have hp23 : p ≠ 23 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((3 * 3 * 3 * 17 : ℕ)).factorization p = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp11, hp17, hp19, hp23]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (3 * 3 * 3 * 17 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((3 * 3 * 3 * 17 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
    rw [hR0pf] at h1
    have h2 : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpD, hDne⟩
    rw [hS] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h | h <;> norm_num at h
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
  have hf23 : 1 ≤ D.factorization 23 := by
    have hmem : 23 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd23 : 23 ∣ D := by
    have h1 : (23 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf23
    simpa using h1
  have hfam2 : (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 * 17 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (3 * 3 * 3 * 17 : ℕ)) (X := D) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((3 * 3 * 3 * 17 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((3 * 3 * 3 * 17 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((3 * 3 * 3 * 17 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((3 * 3 * 3 * 17 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 * 17 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 * 17 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) - (D : ℚ) * I D := by
      rw [← hsplit]
      ring
    linarith [h, h4, hσ]
  have hfam1 : (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 * 17 : ℕ)).divisors, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D / q + 1) : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (3 * 3 * 3 * 17 : ℕ)) (X := D / q) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((3 * 3 * 3 * 17 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D / q), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((3 * 3 * 3 * 17 : ℕ)).divisors, (s : ℚ) *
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
  have ht0 : (((5760 : ℚ) / 4807) : ℚ) ≤ I D := by
    have hprod := w20_prod_f_le_I hDne (L := (fun p => (if p = 11 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))) (by
      intro p hp
      rw [hS] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show (1 : ℕ) ≤ D.factorization 11
        exact hf11
      · show (1 : ℕ) ≤ D.factorization 19
        exact hf19
      · show (1 : ℕ) ≤ D.factorization 23
        exact hf23)
    rw [hS] at hprod
    have heval : (∏ p ∈ ({11, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => (if p = 11 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
        ((5760 : ℚ) / 4807) := by
      norm_num [Finset.prod_insert, Finset.sum_range_succ]
    exact le_trans (le_of_eq heval.symm) hprod
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl
  · have hBle1 : ∀ s ∈ ({3, 9, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 3 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 9 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
    have hBle2 : ∀ s ∈ ({1, 3} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (5 * 3) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
    have hA1 : (∑ s ∈ ({3, 9, 17} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 4807) - w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 4807) - w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (5 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 17} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 4807) - w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 4807) - w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((5760 : ℚ) / 4807) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0097
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 9, 17} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 4807) - w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 4807) - w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 9, 17} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 4807) - w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 4807) - w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((5760 : ℝ) / 4807) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((5760 : ℚ) / 4807) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((5760 : ℝ) / 4807))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((5760 : ℝ) / 4807)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((5760 : ℝ) / 4807)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((5760 : ℚ) / 4807) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 9, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 3 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 9 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
    have hBle2 : ∀ s ∈ ({1, 3} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 7 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (7 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (7 * 3) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
    have hA1 : (∑ s ∈ ({3, 9, 17} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 4807) - w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 4807) - w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (7 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 17} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 4807) - w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 4807) - w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) ≤ (7 : ℚ) * (Psi M (D / 7 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (7 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((5760 : ℚ) / 4807) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0098
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 9, 17} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 4807) - w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (7 : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 4807) - w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 9, 17} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 4807) - w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 4807) - w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((5760 : ℝ) / 4807) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((5760 : ℚ) / 4807) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((5760 : ℝ) / 4807))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((5760 : ℝ) / 4807)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((5760 : ℝ) / 4807)) + 1 / 1000) ≤
        (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((5760 : ℚ) / 4807) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 9, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 3 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 9 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
    have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 13 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (13 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
    have hA1 : (∑ s ∈ ({3, 9, 17} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 4807) - w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 4807) - w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (13 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 17} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 4807) - w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 4807) - w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) ≤ (13 : ℚ) * (Psi M (D / 13 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (13 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((5760 : ℚ) / 4807) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0099
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 9, 17} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 4807) - w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (13 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 4807) - w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 9, 17} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 4807) - w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 4807) - w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((5760 : ℝ) / 4807) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((5760 : ℚ) / 4807) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((5760 : ℝ) / 4807))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((5760 : ℝ) / 4807)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((5760 : ℝ) / 4807)) + 1 / 1000) ≤
        (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((5760 : ℚ) / 4807) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 9, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 3 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 9 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
    have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
    
    have hA1 : (∑ s ∈ ({3, 9, 17} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 4807) - w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 4807) - w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (29 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 17} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 4807) - w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 4807) - w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
      have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((5760 : ℚ) / 4807) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0100
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 9, 17} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 4807) - w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * (0 : ℚ)) =
          (D : ℚ) * (∑ s ∈ ({3, 9, 17} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 4807) - w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 4807) - w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((5760 : ℝ) / 4807) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((5760 : ℚ) / 4807) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((5760 : ℝ) / 4807))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((5760 : ℝ) / 4807)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((5760 : ℝ) / 4807)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((5760 : ℚ) / 4807) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]

set_option maxHeartbeats 6400000 in
theorem w19gapB_nq_19 {M q D : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaB M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hqmem : q ∈ w12QsB)
    (hqD : ¬ q ∣ D) (hS : D.primeFactors = ({17, 19, 23} : Finset ℕ)) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDM : D ∣ M := by
    have hcop : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
    exact hcop.dvd_of_dvd_mul_right hDdvdMq
  have hR0val : (3 * 3 * 3 * 11 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((3 * 3 * 3 * 11 : ℕ)).primeFactors = ({3, 11} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 3 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 11 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 3, 9, 11, 27, 33, 99, 297} ⊆ ((3 * 3 * 3 * 11 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (3 * 3 * 3 * 11 : ℕ) ∣ M / D := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hDM) hD0).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hDM]
    show ((3 * 3 * 3 * 11 : ℕ)).factorization p ≤ M.factorization p - D.factorization p
    by_cases hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((3 * 3 * 3 * 11 : ℕ)).factorization 3 = 3 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 3 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 3 ≤ M.factorization 3 := (le_trans (by norm_num) (w20_betaB_min3 hβ))
        omega
      · have h1 : ((3 * 3 * 3 * 11 : ℕ)).factorization 11 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 11 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 11 := (w20_betaB_min11 hβ)
        omega
      · have h1 : ((3 * 3 * 3 * 11 : ℕ)).factorization 17 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((3 * 3 * 3 * 11 : ℕ)).factorization 19 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((3 * 3 * 3 * 11 : ℕ)).factorization 23 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have hp19 : p ≠ 19 := by intro h; subst h; exact hpPV (by decide)
      have hp23 : p ≠ 23 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((3 * 3 * 3 * 11 : ℕ)).factorization p = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp11, hp17, hp19, hp23]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (3 * 3 * 3 * 11 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((3 * 3 * 3 * 11 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
    rw [hR0pf] at h1
    have h2 : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpD, hDne⟩
    rw [hS] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h | h <;> norm_num at h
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
  have hf23 : 1 ≤ D.factorization 23 := by
    have hmem : 23 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd23 : 23 ∣ D := by
    have h1 : (23 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf23
    simpa using h1
  have hfam2 : (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 * 11 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (3 * 3 * 3 * 11 : ℕ)) (X := D) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((3 * 3 * 3 * 11 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((3 * 3 * 3 * 11 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((3 * 3 * 3 * 11 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((3 * 3 * 3 * 11 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 * 11 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 * 11 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) - (D : ℚ) * I D := by
      rw [← hsplit]
      ring
    linarith [h, h4, hσ]
  have hfam1 : (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 * 11 : ℕ)).divisors, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D / q + 1) : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (3 * 3 * 3 * 11 : ℕ)) (X := D / q) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((3 * 3 * 3 * 11 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D / q), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((3 * 3 * 3 * 11 : ℕ)).divisors, (s : ℚ) *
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
  have ht0 : (((8640 : ℚ) / 7429) : ℚ) ≤ I D := by
    have hprod := w20_prod_f_le_I hDne (L := (fun p => (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))) (by
      intro p hp
      rw [hS] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show (1 : ℕ) ≤ D.factorization 17
        exact hf17
      · show (1 : ℕ) ≤ D.factorization 19
        exact hf19
      · show (1 : ℕ) ≤ D.factorization 23
        exact hf23)
    rw [hS] at hprod
    have heval : (∏ p ∈ ({17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
        ((8640 : ℚ) / 7429) := by
      norm_num [Finset.prod_insert, Finset.sum_range_succ]
    exact le_trans (le_of_eq heval.symm) hprod
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl
  · have hBle1 : ∀ s ∈ ({3, 9, 11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 3 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 9 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
    have hBle2 : ∀ s ∈ ({1, 3} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (5 * 3) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
    have hA1 : (∑ s ∈ ({3, 9, 11} : Finset ℕ), (s : ℚ) * (((8640 : ℚ) / 7429) - w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((8640 : ℚ) / 7429) - w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (5 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 11} : Finset ℕ), (s : ℚ) * (((8640 : ℚ) / 7429) - w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((8640 : ℚ) / 7429) - w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((8640 : ℚ) / 7429) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0101
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 9, 11} : Finset ℕ), (s : ℚ) * (((8640 : ℚ) / 7429) - w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((8640 : ℚ) / 7429) - w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 9, 11} : Finset ℕ), (s : ℚ) * (((8640 : ℚ) / 7429) - w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((8640 : ℚ) / 7429) - w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((8640 : ℝ) / 7429) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((8640 : ℚ) / 7429) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((8640 : ℝ) / 7429))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((8640 : ℝ) / 7429)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((8640 : ℝ) / 7429)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((8640 : ℚ) / 7429) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 9, 11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 3 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 9 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
    have hBle2 : ∀ s ∈ ({1, 3} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 7 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (7 * 1) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (7 * 3) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
    have hA1 : (∑ s ∈ ({3, 9, 11} : Finset ℕ), (s : ℚ) * (((8640 : ℚ) / 7429) - w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((8640 : ℚ) / 7429) - w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (7 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 11} : Finset ℕ), (s : ℚ) * (((8640 : ℚ) / 7429) - w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((8640 : ℚ) / 7429) - w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) ≤ (7 : ℚ) * (Psi M (D / 7 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (7 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((8640 : ℚ) / 7429) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0102
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 9, 11} : Finset ℕ), (s : ℚ) * (((8640 : ℚ) / 7429) - w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (7 : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((8640 : ℚ) / 7429) - w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 9, 11} : Finset ℕ), (s : ℚ) * (((8640 : ℚ) / 7429) - w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((8640 : ℚ) / 7429) - w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((8640 : ℝ) / 7429) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((8640 : ℚ) / 7429) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((8640 : ℝ) / 7429))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((8640 : ℝ) / 7429)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((8640 : ℝ) / 7429)) + 1 / 1000) ≤
        (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((8640 : ℚ) / 7429) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 9, 11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 3 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 9 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
    have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 13 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (13 * 1) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
    have hA1 : (∑ s ∈ ({3, 9, 11} : Finset ℕ), (s : ℚ) * (((8640 : ℚ) / 7429) - w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((8640 : ℚ) / 7429) - w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (13 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 11} : Finset ℕ), (s : ℚ) * (((8640 : ℚ) / 7429) - w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((8640 : ℚ) / 7429) - w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) ≤ (13 : ℚ) * (Psi M (D / 13 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (13 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((8640 : ℚ) / 7429) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0103
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 9, 11} : Finset ℕ), (s : ℚ) * (((8640 : ℚ) / 7429) - w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (13 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((8640 : ℚ) / 7429) - w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 9, 11} : Finset ℕ), (s : ℚ) * (((8640 : ℚ) / 7429) - w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((8640 : ℚ) / 7429) - w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((8640 : ℝ) / 7429) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((8640 : ℚ) / 7429) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((8640 : ℝ) / 7429))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((8640 : ℝ) / 7429)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((8640 : ℝ) / 7429)) + 1 / 1000) ≤
        (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((8640 : ℚ) / 7429) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 9, 11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 3 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 9 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
    have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
    
    have hA1 : (∑ s ∈ ({3, 9, 11} : Finset ℕ), (s : ℚ) * (((8640 : ℚ) / 7429) - w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((8640 : ℚ) / 7429) - w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (29 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 11} : Finset ℕ), (s : ℚ) * (((8640 : ℚ) / 7429) - w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((8640 : ℚ) / 7429) - w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
      have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((8640 : ℚ) / 7429) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0104
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 9, 11} : Finset ℕ), (s : ℚ) * (((8640 : ℚ) / 7429) - w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * (0 : ℚ)) =
          (D : ℚ) * (∑ s ∈ ({3, 9, 11} : Finset ℕ), (s : ℚ) * (((8640 : ℚ) / 7429) - w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((8640 : ℚ) / 7429) - w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((8640 : ℝ) / 7429) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((8640 : ℚ) / 7429) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((8640 : ℝ) / 7429))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((8640 : ℝ) / 7429)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((8640 : ℝ) / 7429)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((8640 : ℚ) / 7429) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]

set_option maxHeartbeats 6400000 in
theorem w19gapB_nq_20 {M q D : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaB M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hqmem : q ∈ w12QsB)
    (hqD : ¬ q ∣ D) (hS : D.primeFactors = ({3, 11, 17, 19} : Finset ℕ)) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDM : D ∣ M := by
    have hcop : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
    exact hcop.dvd_of_dvd_mul_right hDdvdMq
  have hR0val : (23 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((23 : ℕ)).primeFactors = ({23} : Finset ℕ) := by rw [Nat.Prime.primeFactors (show Nat.Prime 23 by norm_num)]
  have hDivList : {1, 23} ⊆ ((23 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (23 : ℕ) ∣ M / D := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hDM) hD0).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hDM]
    show ((23 : ℕ)).factorization p ≤ M.factorization p - D.factorization p
    by_cases hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((23 : ℕ)).factorization 3 = 0 := by rw [Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((23 : ℕ)).factorization 11 = 0 := by rw [Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((23 : ℕ)).factorization 17 = 0 := by rw [Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((23 : ℕ)).factorization 19 = 0 := by rw [Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((23 : ℕ)).factorization 23 = 1 := by rw [Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 23 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 23 := (w20_betaB_min23 hβ)
        omega
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have hp19 : p ≠ 19 := by intro h; subst h; exact hpPV (by decide)
      have hp23 : p ≠ 23 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((23 : ℕ)).factorization p = 0 := by rw [Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp11, hp17, hp19, hp23]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (23 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((23 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
    rw [hR0pf] at h1
    have h2 : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpD, hDne⟩
    rw [hS] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl <;> rcases h2 with h | h | h | h <;> norm_num at h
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
  have hf19 : 1 ≤ D.factorization 19 := by
    have hmem : 19 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd19 : 19 ∣ D := by
    have h1 : (19 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf19
    simpa using h1
  have hfam2 : (D : ℚ) * (∑ s ∈ ((23 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (23 : ℕ)) (X := D) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((23 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((23 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((23 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((23 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((23 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((23 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) - (D : ℚ) * I D := by
      rw [← hsplit]
      ring
    linarith [h, h4, hσ]
  have hfam1 : (D : ℚ) * (∑ s ∈ ((23 : ℕ)).divisors, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D / q + 1) : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (23 : ℕ)) (X := D / q) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((23 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D / q), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((23 : ℕ)).divisors, (s : ℚ) *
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
    have ht0 : (((5760 : ℚ) / 3553) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else 1)))))) (by
        intro p hp
        rw [hS] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 3
          exact hf3
        · show (1 : ℕ) ≤ D.factorization 11
          exact hf11
        · show (1 : ℕ) ≤ D.factorization 17
          exact hf17
        · show (1 : ℕ) ≤ D.factorization 19
          exact hf19)
      rw [hS] at hprod
      have heval : (∏ p ∈ ({3, 11, 17, 19} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((5760 : ℚ) / 3553) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl | rfl | rfl | rfl
    · have hBle1 : ∀ s ∈ ({23} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17, 19} : Finset ℕ) ({3} : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 23 ({3} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hBle2 : ∀ s ∈ ({1, 23} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17, 19} : Finset ℕ) ({3} : Finset ℕ) (5 * s) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 1) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa (5 * 1) ({3} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
        · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 23) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa (5 * 23) ({3} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hA1 : (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) ({3} : Finset ℕ) s)) ≤
          ∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1, 23} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) ({3} : Finset ℕ) (5 * s))) ≤
          ∑ s ∈ ({1, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (5 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) ({3} : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 23} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) ({3} : Finset ℕ) (5 * s)))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((5760 : ℚ) / 3553) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0105
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) ({3} : Finset ℕ) s)) + (5 : ℚ) * (∑ s ∈ ({1, 23} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) ({3} : Finset ℕ) (5 * s)))) =
            (D : ℚ) * (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) ({3} : Finset ℕ) s)) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 23} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) ({3} : Finset ℕ) (5 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((5760 : ℝ) / 3553) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((5760 : ℚ) / 3553) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((5760 : ℝ) / 3553))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((5760 : ℝ) / 3553)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((5760 : ℝ) / 3553)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((5760 : ℚ) / 3553) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({23} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17, 19} : Finset ℕ) ({3} : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 23 ({3} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hBle2 : ∀ s ∈ ({1, 23} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 7 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17, 19} : Finset ℕ) ({3} : Finset ℕ) (7 * s) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 1) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa (7 * 1) ({3} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
        · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 23) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa (7 * 23) ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa (7 * 23) ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa (7 * 23) ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa (7 * 23) ({3} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hA1 : (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) ({3} : Finset ℕ) s)) ≤
          ∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1, 23} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) ({3} : Finset ℕ) (7 * s))) ≤
          ∑ s ∈ ({1, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (7 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) ({3} : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 23} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) ({3} : Finset ℕ) (7 * s)))) ≤ (7 : ℚ) * (Psi M (D / 7 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (7 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((5760 : ℚ) / 3553) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0107
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) ({3} : Finset ℕ) s)) + (7 : ℚ) * (∑ s ∈ ({1, 23} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) ({3} : Finset ℕ) (7 * s)))) =
            (D : ℚ) * (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) ({3} : Finset ℕ) s)) + (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 23} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) ({3} : Finset ℕ) (7 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((5760 : ℝ) / 3553) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((5760 : ℚ) / 3553) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((5760 : ℝ) / 3553))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((5760 : ℝ) / 3553)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((5760 : ℝ) / 3553)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((5760 : ℚ) / 3553) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({23} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17, 19} : Finset ℕ) ({3} : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 23 ({3} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 13 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17, 19} : Finset ℕ) ({3} : Finset ℕ) (13 * s) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 1) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa (13 * 1) ({3} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hA1 : (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) ({3} : Finset ℕ) s)) ≤
          ∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) ({3} : Finset ℕ) (13 * s))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (13 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) ({3} : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) ({3} : Finset ℕ) (13 * s)))) ≤ (13 : ℚ) * (Psi M (D / 13 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (13 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((5760 : ℚ) / 3553) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0109
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) ({3} : Finset ℕ) s)) + (13 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) ({3} : Finset ℕ) (13 * s)))) =
            (D : ℚ) * (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) ({3} : Finset ℕ) s)) + (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) ({3} : Finset ℕ) (13 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((5760 : ℝ) / 3553) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((5760 : ℚ) / 3553) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((5760 : ℝ) / 3553))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((5760 : ℝ) / 3553)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((5760 : ℝ) / 3553)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((5760 : ℚ) / 3553) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({23} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17, 19} : Finset ℕ) ({3} : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 23 ({3} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17, 19} : Finset ℕ) ({3} : Finset ℕ) (29 * s) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 1) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa (29 * 1) ({3} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hA1 : (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) ({3} : Finset ℕ) s)) ≤
          ∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) ({3} : Finset ℕ) (29 * s))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (29 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) ({3} : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) ({3} : Finset ℕ) (29 * s)))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((5760 : ℚ) / 3553) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0111
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) ({3} : Finset ℕ) s)) + (29 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) ({3} : Finset ℕ) (29 * s)))) =
            (D : ℚ) * (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) ({3} : Finset ℕ) s)) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) ({3} : Finset ℕ) (29 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((5760 : ℝ) / 3553) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((5760 : ℚ) / 3553) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((5760 : ℝ) / 3553))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((5760 : ℝ) / 3553)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((5760 : ℝ) / 3553)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((5760 : ℚ) / 3553) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
  · have hfL3 : 2 ≤ D.factorization 3 := by omega
    have ht0 : (((6240 : ℚ) / 3553) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else 1)))))) (by
        intro p hp
        rw [hS] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · show (2 : ℕ) ≤ D.factorization 3
          exact hfL3
        · show (1 : ℕ) ≤ D.factorization 11
          exact hf11
        · show (1 : ℕ) ≤ D.factorization 17
          exact hf17
        · show (1 : ℕ) ≤ D.factorization 19
          exact hf19)
      rw [hS] at hprod
      have heval : (∏ p ∈ ({3, 11, 17, 19} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((6240 : ℚ) / 3553) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl | rfl | rfl | rfl
    · have hBle1 : ∀ s ∈ ({23} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17, 19} : Finset ℕ) (∅ : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 23 (∅ : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17, 19} : Finset ℕ) (∅ : Finset ℕ) (5 * s) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hA1 : (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((6240 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) (∅ : Finset ℕ) s)) ≤
          ∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((6240 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) (∅ : Finset ℕ) (5 * s))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (5 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((6240 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) (∅ : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((6240 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) (∅ : Finset ℕ) (5 * s)))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((6240 : ℚ) / 3553) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0106
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((6240 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) (∅ : Finset ℕ) s)) + (5 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((6240 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) (∅ : Finset ℕ) (5 * s)))) =
            (D : ℚ) * (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((6240 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) (∅ : Finset ℕ) s)) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((6240 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) (∅ : Finset ℕ) (5 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((6240 : ℝ) / 3553) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((6240 : ℚ) / 3553) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((6240 : ℝ) / 3553))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((6240 : ℝ) / 3553)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((6240 : ℝ) / 3553)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((6240 : ℚ) / 3553) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({23} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17, 19} : Finset ℕ) (∅ : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 23 (∅ : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 7 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17, 19} : Finset ℕ) (∅ : Finset ℕ) (7 * s) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa (7 * 1) (∅ : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hA1 : (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((6240 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) (∅ : Finset ℕ) s)) ≤
          ∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((6240 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) (∅ : Finset ℕ) (7 * s))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (7 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((6240 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) (∅ : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((6240 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) (∅ : Finset ℕ) (7 * s)))) ≤ (7 : ℚ) * (Psi M (D / 7 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (7 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((6240 : ℚ) / 3553) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0108
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((6240 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) (∅ : Finset ℕ) s)) + (7 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((6240 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) (∅ : Finset ℕ) (7 * s)))) =
            (D : ℚ) * (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((6240 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) (∅ : Finset ℕ) s)) + (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((6240 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) (∅ : Finset ℕ) (7 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((6240 : ℝ) / 3553) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((6240 : ℚ) / 3553) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((6240 : ℝ) / 3553))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((6240 : ℝ) / 3553)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((6240 : ℝ) / 3553)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((6240 : ℚ) / 3553) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({23} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17, 19} : Finset ℕ) (∅ : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 23 (∅ : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 13 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17, 19} : Finset ℕ) (∅ : Finset ℕ) (13 * s) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa (13 * 1) (∅ : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hA1 : (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((6240 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) (∅ : Finset ℕ) s)) ≤
          ∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((6240 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) (∅ : Finset ℕ) (13 * s))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (13 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((6240 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) (∅ : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((6240 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) (∅ : Finset ℕ) (13 * s)))) ≤ (13 : ℚ) * (Psi M (D / 13 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (13 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((6240 : ℚ) / 3553) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0110
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((6240 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) (∅ : Finset ℕ) s)) + (13 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((6240 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) (∅ : Finset ℕ) (13 * s)))) =
            (D : ℚ) * (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((6240 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) (∅ : Finset ℕ) s)) + (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((6240 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) (∅ : Finset ℕ) (13 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((6240 : ℝ) / 3553) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((6240 : ℚ) / 3553) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((6240 : ℝ) / 3553))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((6240 : ℝ) / 3553)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((6240 : ℝ) / 3553)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((6240 : ℚ) / 3553) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({23} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17, 19} : Finset ℕ) (∅ : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 23 (∅ : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17, 19} : Finset ℕ) (∅ : Finset ℕ) (29 * s) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa (29 * 1) (∅ : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hA1 : (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((6240 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) (∅ : Finset ℕ) s)) ≤
          ∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((6240 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) (∅ : Finset ℕ) (29 * s))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (29 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((6240 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) (∅ : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((6240 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) (∅ : Finset ℕ) (29 * s)))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((6240 : ℚ) / 3553) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0112
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((6240 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) (∅ : Finset ℕ) s)) + (29 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((6240 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) (∅ : Finset ℕ) (29 * s)))) =
            (D : ℚ) * (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((6240 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) (∅ : Finset ℕ) s)) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((6240 : ℚ) / 3553) - w20Bval ({3, 11, 17, 19} : Finset ℕ) (∅ : Finset ℕ) (29 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((6240 : ℝ) / 3553) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((6240 : ℚ) / 3553) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((6240 : ℝ) / 3553))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((6240 : ℝ) / 3553)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((6240 : ℝ) / 3553)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((6240 : ℚ) / 3553) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]






open Finset

set_option maxHeartbeats 6400000 in
theorem w19gapB_nq_21 {M q D : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaB M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hqmem : q ∈ w12QsB)
    (hqD : ¬ q ∣ D) (hS : D.primeFactors = ({3, 11, 17, 23} : Finset ℕ)) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDM : D ∣ M := by
    have hcop : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
    exact hcop.dvd_of_dvd_mul_right hDdvdMq
  have hR0val : (19 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((19 : ℕ)).primeFactors = ({19} : Finset ℕ) := by rw [Nat.Prime.primeFactors (show Nat.Prime 19 by norm_num)]
  have hDivList : {1, 19} ⊆ ((19 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (19 : ℕ) ∣ M / D := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hDM) hD0).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hDM]
    show ((19 : ℕ)).factorization p ≤ M.factorization p - D.factorization p
    by_cases hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((19 : ℕ)).factorization 3 = 0 := by rw [Nat.Prime.factorization (show Nat.Prime 19 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((19 : ℕ)).factorization 11 = 0 := by rw [Nat.Prime.factorization (show Nat.Prime 19 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((19 : ℕ)).factorization 17 = 0 := by rw [Nat.Prime.factorization (show Nat.Prime 19 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((19 : ℕ)).factorization 19 = 1 := by rw [Nat.Prime.factorization (show Nat.Prime 19 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 19 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 19 := (w20_betaB_min19 hβ)
        omega
      · have h1 : ((19 : ℕ)).factorization 23 = 0 := by rw [Nat.Prime.factorization (show Nat.Prime 19 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have hp19 : p ≠ 19 := by intro h; subst h; exact hpPV (by decide)
      have hp23 : p ≠ 23 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((19 : ℕ)).factorization p = 0 := by rw [Nat.Prime.factorization (show Nat.Prime 19 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp11, hp17, hp19, hp23]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (19 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((19 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
    rw [hR0pf] at h1
    have h2 : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpD, hDne⟩
    rw [hS] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl <;> rcases h2 with h | h | h | h <;> norm_num at h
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
  have hf23 : 1 ≤ D.factorization 23 := by
    have hmem : 23 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd23 : 23 ∣ D := by
    have h1 : (23 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf23
    simpa using h1
  have hfam2 : (D : ℚ) * (∑ s ∈ ((19 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (19 : ℕ)) (X := D) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((19 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((19 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((19 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((19 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((19 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((19 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) - (D : ℚ) * I D := by
      rw [← hsplit]
      ring
    linarith [h, h4, hσ]
  have hfam1 : (D : ℚ) * (∑ s ∈ ((19 : ℕ)).divisors, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D / q + 1) : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (19 : ℕ)) (X := D / q) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((19 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D / q), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((19 : ℕ)).divisors, (s : ℚ) *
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
    have ht0 : (((6912 : ℚ) / 4301) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 23 then 1 else 1)))))) (by
        intro p hp
        rw [hS] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 3
          exact hf3
        · show (1 : ℕ) ≤ D.factorization 11
          exact hf11
        · show (1 : ℕ) ≤ D.factorization 17
          exact hf17
        · show (1 : ℕ) ≤ D.factorization 23
          exact hf23)
      rw [hS] at hprod
      have heval : (∏ p ∈ ({3, 11, 17, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 23 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((6912 : ℚ) / 4301) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl | rfl | rfl | rfl
    · have hBle1 : ∀ s ∈ ({19} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 19 ({3} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 1) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa (5 * 1) ({3} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((6912 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((6912 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (5 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((6912 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((19 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((6912 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ))))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((19 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((6912 : ℚ) / 4301) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0113
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((6912 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (5 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((6912 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ))))) =
            (D : ℚ) * (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((6912 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((6912 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((6912 : ℝ) / 4301) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((6912 : ℚ) / 4301) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((6912 : ℝ) / 4301))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((6912 : ℝ) / 4301)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((6912 : ℝ) / 4301)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((6912 : ℚ) / 4301) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({19} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 19 ({3} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 7 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa (7 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 1) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa (7 * 1) ({3} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((6912 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((6912 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa (7 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (7 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((6912 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((19 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((6912 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa (7 * s) ({3} : Finset ℕ))))) ≤ (7 : ℚ) * (Psi M (D / 7 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((19 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (7 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((6912 : ℚ) / 4301) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0115
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((6912 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (7 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((6912 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa (7 * s) ({3} : Finset ℕ))))) =
            (D : ℚ) * (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((6912 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((6912 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa (7 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((6912 : ℝ) / 4301) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((6912 : ℚ) / 4301) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((6912 : ℝ) / 4301))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((6912 : ℝ) / 4301)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((6912 : ℝ) / 4301)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((6912 : ℚ) / 4301) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({19} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 19 ({3} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 13 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa (13 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 1) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa (13 * 1) ({3} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((6912 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((6912 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa (13 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (13 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((6912 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((19 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((6912 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa (13 * s) ({3} : Finset ℕ))))) ≤ (13 : ℚ) * (Psi M (D / 13 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((19 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (13 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((6912 : ℚ) / 4301) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0117
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((6912 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (13 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((6912 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa (13 * s) ({3} : Finset ℕ))))) =
            (D : ℚ) * (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((6912 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((6912 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa (13 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((6912 : ℝ) / 4301) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((6912 : ℚ) / 4301) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((6912 : ℝ) / 4301))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((6912 : ℝ) / 4301)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((6912 : ℝ) / 4301)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((6912 : ℚ) / 4301) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({19} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 19 ({3} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa (29 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((6912 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((6912 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa (29 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (29 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((6912 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((19 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((6912 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa (29 * s) ({3} : Finset ℕ))))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((19 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((6912 : ℚ) / 4301) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0119
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((6912 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (29 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((6912 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((6912 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa (29 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((6912 : ℝ) / 4301) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((6912 : ℚ) / 4301) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((6912 : ℝ) / 4301))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((6912 : ℝ) / 4301)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((6912 : ℝ) / 4301)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((6912 : ℚ) / 4301) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
  · have hfL3 : 2 ≤ D.factorization 3 := by omega
    have ht0 : (((7488 : ℚ) / 4301) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 23 then 1 else 1)))))) (by
        intro p hp
        rw [hS] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · show (2 : ℕ) ≤ D.factorization 3
          exact hfL3
        · show (1 : ℕ) ≤ D.factorization 11
          exact hf11
        · show (1 : ℕ) ≤ D.factorization 17
          exact hf17
        · show (1 : ℕ) ≤ D.factorization 23
          exact hf23)
      rw [hS] at hprod
      have heval : (∏ p ∈ ({3, 11, 17, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 23 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((7488 : ℚ) / 4301) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl | rfl | rfl | rfl
    · have hBle1 : ∀ s ∈ ({19} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 19 (∅ : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((7488 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((7488 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (5 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((7488 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((19 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((7488 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((19 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((7488 : ℚ) / 4301) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0114
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((7488 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((7488 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) =
            (D : ℚ) * (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((7488 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((7488 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((7488 : ℝ) / 4301) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((7488 : ℚ) / 4301) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((7488 : ℝ) / 4301))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((7488 : ℝ) / 4301)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((7488 : ℝ) / 4301)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((7488 : ℚ) / 4301) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({19} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 19 (∅ : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 7 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa (7 * 1) (∅ : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((7488 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((7488 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (7 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((7488 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((19 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((7488 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) ≤ (7 : ℚ) * (Psi M (D / 7 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((19 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (7 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((7488 : ℚ) / 4301) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0116
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((7488 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (7 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((7488 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) =
            (D : ℚ) * (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((7488 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((7488 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((7488 : ℝ) / 4301) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((7488 : ℚ) / 4301) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((7488 : ℝ) / 4301))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((7488 : ℝ) / 4301)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((7488 : ℝ) / 4301)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((7488 : ℚ) / 4301) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({19} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 19 (∅ : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 13 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa (13 * 1) (∅ : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((7488 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((7488 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (13 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((7488 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((19 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((7488 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) ≤ (13 : ℚ) * (Psi M (D / 13 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((19 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (13 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((7488 : ℚ) / 4301) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0118
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((7488 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (13 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((7488 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) =
            (D : ℚ) * (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((7488 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((7488 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((7488 : ℝ) / 4301) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((7488 : ℚ) / 4301) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((7488 : ℝ) / 4301))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((7488 : ℝ) / 4301)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((7488 : ℝ) / 4301)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((7488 : ℚ) / 4301) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({19} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 19 (∅ : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((7488 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((7488 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (29 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((7488 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((19 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((7488 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((19 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((7488 : ℚ) / 4301) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0120
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((7488 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((7488 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((7488 : ℚ) / 4301) - w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((7488 : ℝ) / 4301) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((7488 : ℚ) / 4301) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((7488 : ℝ) / 4301))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((7488 : ℝ) / 4301)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((7488 : ℝ) / 4301)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((7488 : ℚ) / 4301) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]

set_option maxHeartbeats 6400000 in
theorem w19gapB_nq_22 {M q D : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaB M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hqmem : q ∈ w12QsB)
    (hqD : ¬ q ∣ D) (hS : D.primeFactors = ({3, 11, 19, 23} : Finset ℕ)) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDM : D ∣ M := by
    have hcop : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
    exact hcop.dvd_of_dvd_mul_right hDdvdMq
  have hR0val : (17 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((17 : ℕ)).primeFactors = ({17} : Finset ℕ) := by rw [Nat.Prime.primeFactors (show Nat.Prime 17 by norm_num)]
  have hDivList : {1, 17} ⊆ ((17 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (17 : ℕ) ∣ M / D := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hDM) hD0).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hDM]
    show ((17 : ℕ)).factorization p ≤ M.factorization p - D.factorization p
    by_cases hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((17 : ℕ)).factorization 3 = 0 := by rw [Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((17 : ℕ)).factorization 11 = 0 := by rw [Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((17 : ℕ)).factorization 17 = 1 := by rw [Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 17 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 17 := (w20_betaB_min17 hβ)
        omega
      · have h1 : ((17 : ℕ)).factorization 19 = 0 := by rw [Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((17 : ℕ)).factorization 23 = 0 := by rw [Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have hp19 : p ≠ 19 := by intro h; subst h; exact hpPV (by decide)
      have hp23 : p ≠ 23 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((17 : ℕ)).factorization p = 0 := by rw [Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp11, hp17, hp19, hp23]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (17 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((17 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
    rw [hR0pf] at h1
    have h2 : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpD, hDne⟩
    rw [hS] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl <;> rcases h2 with h | h | h | h <;> norm_num at h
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
  have hf23 : 1 ≤ D.factorization 23 := by
    have hmem : 23 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd23 : 23 ∣ D := by
    have h1 : (23 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf23
    simpa using h1
  have hfam2 : (D : ℚ) * (∑ s ∈ ((17 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (17 : ℕ)) (X := D) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((17 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((17 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((17 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((17 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((17 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((17 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) - (D : ℚ) * I D := by
      rw [← hsplit]
      ring
    linarith [h, h4, hσ]
  have hfam1 : (D : ℚ) * (∑ s ∈ ((17 : ℕ)).divisors, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D / q + 1) : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (17 : ℕ)) (X := D / q) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((17 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D / q), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((17 : ℕ)).divisors, (s : ℚ) *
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
    have ht0 : (((7680 : ℚ) / 4807) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => (if p = 3 then 1 else (if p = 11 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) (by
        intro p hp
        rw [hS] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 3
          exact hf3
        · show (1 : ℕ) ≤ D.factorization 11
          exact hf11
        · show (1 : ℕ) ≤ D.factorization 19
          exact hf19
        · show (1 : ℕ) ≤ D.factorization 23
          exact hf23)
      rw [hS] at hprod
      have heval : (∏ p ∈ ({3, 11, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => (if p = 3 then 1 else (if p = 11 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((7680 : ℚ) / 4807) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl | rfl | rfl | rfl
    · have hBle1 : ∀ s ∈ ({17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 17 ({3} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 1) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa (5 * 1) ({3} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((7680 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((7680 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (5 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((7680 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((7680 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ))))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((7680 : ℚ) / 4807) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0121
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((7680 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (5 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((7680 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ))))) =
            (D : ℚ) * (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((7680 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((7680 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((7680 : ℝ) / 4807) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((7680 : ℚ) / 4807) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((7680 : ℝ) / 4807))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((7680 : ℝ) / 4807)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((7680 : ℝ) / 4807)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((7680 : ℚ) / 4807) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 17 ({3} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 7 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa (7 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 1) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa (7 * 1) ({3} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((7680 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((7680 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa (7 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (7 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((7680 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((7680 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa (7 * s) ({3} : Finset ℕ))))) ≤ (7 : ℚ) * (Psi M (D / 7 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (7 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((7680 : ℚ) / 4807) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0123
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((7680 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (7 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((7680 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa (7 * s) ({3} : Finset ℕ))))) =
            (D : ℚ) * (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((7680 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((7680 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa (7 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((7680 : ℝ) / 4807) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((7680 : ℚ) / 4807) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((7680 : ℝ) / 4807))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((7680 : ℝ) / 4807)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((7680 : ℝ) / 4807)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((7680 : ℚ) / 4807) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 17 ({3} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 13 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa (13 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 1) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa (13 * 1) ({3} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((7680 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((7680 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa (13 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (13 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((7680 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((7680 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa (13 * s) ({3} : Finset ℕ))))) ≤ (13 : ℚ) * (Psi M (D / 13 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (13 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((7680 : ℚ) / 4807) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0125
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((7680 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (13 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((7680 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa (13 * s) ({3} : Finset ℕ))))) =
            (D : ℚ) * (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((7680 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((7680 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa (13 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((7680 : ℝ) / 4807) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((7680 : ℚ) / 4807) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((7680 : ℝ) / 4807))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((7680 : ℝ) / 4807)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((7680 : ℝ) / 4807)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((7680 : ℚ) / 4807) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 17 ({3} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa (29 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((7680 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((7680 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa (29 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (29 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((7680 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((7680 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa (29 * s) ({3} : Finset ℕ))))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((7680 : ℚ) / 4807) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0127
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((7680 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (29 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((7680 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((7680 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa (29 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((7680 : ℝ) / 4807) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((7680 : ℚ) / 4807) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((7680 : ℝ) / 4807))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((7680 : ℝ) / 4807)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((7680 : ℝ) / 4807)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((7680 : ℚ) / 4807) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
  · have hfL3 : 2 ≤ D.factorization 3 := by omega
    have ht0 : (((8320 : ℚ) / 4807) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => (if p = 3 then 2 else (if p = 11 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) (by
        intro p hp
        rw [hS] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · show (2 : ℕ) ≤ D.factorization 3
          exact hfL3
        · show (1 : ℕ) ≤ D.factorization 11
          exact hf11
        · show (1 : ℕ) ≤ D.factorization 19
          exact hf19
        · show (1 : ℕ) ≤ D.factorization 23
          exact hf23)
      rw [hS] at hprod
      have heval : (∏ p ∈ ({3, 11, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => (if p = 3 then 2 else (if p = 11 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((8320 : ℚ) / 4807) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl | rfl | rfl | rfl
    · have hBle1 : ∀ s ∈ ({17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 17 (∅ : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((8320 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((8320 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (5 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((8320 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((8320 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((8320 : ℚ) / 4807) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0122
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((8320 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((8320 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) =
            (D : ℚ) * (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((8320 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((8320 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((8320 : ℝ) / 4807) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((8320 : ℚ) / 4807) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((8320 : ℝ) / 4807))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((8320 : ℝ) / 4807)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((8320 : ℝ) / 4807)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((8320 : ℚ) / 4807) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 17 (∅ : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 7 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa (7 * 1) (∅ : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((8320 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((8320 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (7 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((8320 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((8320 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) ≤ (7 : ℚ) * (Psi M (D / 7 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (7 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((8320 : ℚ) / 4807) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0124
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((8320 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (7 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((8320 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) =
            (D : ℚ) * (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((8320 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((8320 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((8320 : ℝ) / 4807) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((8320 : ℚ) / 4807) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((8320 : ℝ) / 4807))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((8320 : ℝ) / 4807)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((8320 : ℝ) / 4807)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((8320 : ℚ) / 4807) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 17 (∅ : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 13 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa (13 * 1) (∅ : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((8320 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((8320 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (13 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((8320 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((8320 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) ≤ (13 : ℚ) * (Psi M (D / 13 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (13 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((8320 : ℚ) / 4807) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0126
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((8320 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (13 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((8320 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) =
            (D : ℚ) * (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((8320 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((8320 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((8320 : ℝ) / 4807) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((8320 : ℚ) / 4807) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((8320 : ℝ) / 4807))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((8320 : ℝ) / 4807)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((8320 : ℝ) / 4807)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((8320 : ℚ) / 4807) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 17 (∅ : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((8320 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((8320 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (29 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((8320 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((8320 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((8320 : ℚ) / 4807) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0128
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((8320 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((8320 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((8320 : ℚ) / 4807) - w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((8320 : ℝ) / 4807) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((8320 : ℚ) / 4807) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((8320 : ℝ) / 4807))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((8320 : ℝ) / 4807)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((8320 : ℝ) / 4807)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((8320 : ℚ) / 4807) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]

set_option maxHeartbeats 6400000 in
theorem w19gapB_nq_23 {M q D : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaB M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hqmem : q ∈ w12QsB)
    (hqD : ¬ q ∣ D) (hS : D.primeFactors = ({3, 17, 19, 23} : Finset ℕ)) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDM : D ∣ M := by
    have hcop : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
    exact hcop.dvd_of_dvd_mul_right hDdvdMq
  have hR0val : (11 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((11 : ℕ)).primeFactors = ({11} : Finset ℕ) := by rw [Nat.Prime.primeFactors (show Nat.Prime 11 by norm_num)]
  have hDivList : {1, 11} ⊆ ((11 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (11 : ℕ) ∣ M / D := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hDM) hD0).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hDM]
    show ((11 : ℕ)).factorization p ≤ M.factorization p - D.factorization p
    by_cases hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((11 : ℕ)).factorization 3 = 0 := by rw [Nat.Prime.factorization (show Nat.Prime 11 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((11 : ℕ)).factorization 11 = 1 := by rw [Nat.Prime.factorization (show Nat.Prime 11 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 11 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 11 := (w20_betaB_min11 hβ)
        omega
      · have h1 : ((11 : ℕ)).factorization 17 = 0 := by rw [Nat.Prime.factorization (show Nat.Prime 11 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((11 : ℕ)).factorization 19 = 0 := by rw [Nat.Prime.factorization (show Nat.Prime 11 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((11 : ℕ)).factorization 23 = 0 := by rw [Nat.Prime.factorization (show Nat.Prime 11 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have hp19 : p ≠ 19 := by intro h; subst h; exact hpPV (by decide)
      have hp23 : p ≠ 23 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((11 : ℕ)).factorization p = 0 := by rw [Nat.Prime.factorization (show Nat.Prime 11 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp11, hp17, hp19, hp23]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (11 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((11 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
    rw [hR0pf] at h1
    have h2 : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpD, hDne⟩
    rw [hS] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl <;> rcases h2 with h | h | h | h <;> norm_num at h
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
  have hfam2 : (D : ℚ) * (∑ s ∈ ((11 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (11 : ℕ)) (X := D) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((11 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((11 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((11 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((11 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((11 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((11 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) - (D : ℚ) * I D := by
      rw [← hsplit]
      ring
    linarith [h, h4, hσ]
  have hfam1 : (D : ℚ) * (∑ s ∈ ((11 : ℕ)).divisors, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D / q + 1) : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (11 : ℕ)) (X := D / q) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((11 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D / q), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((11 : ℕ)).divisors, (s : ℚ) *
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
    have ht0 : (((11520 : ℚ) / 7429) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => (if p = 3 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) (by
        intro p hp
        rw [hS] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 3
          exact hf3
        · show (1 : ℕ) ≤ D.factorization 17
          exact hf17
        · show (1 : ℕ) ≤ D.factorization 19
          exact hf19
        · show (1 : ℕ) ≤ D.factorization 23
          exact hf23)
      rw [hS] at hprod
      have heval : (∏ p ∈ ({3, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => (if p = 3 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((11520 : ℚ) / 7429) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl | rfl | rfl | rfl
    · have hBle1 : ∀ s ∈ ({11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 11 ({3} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 11 ({3} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 1) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa (5 * 1) ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa (5 * 1) ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa (5 * 1) ({3} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa (5 * 1) ({3} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((11520 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((11520 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (5 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((11520 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((11520 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ))))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((11520 : ℚ) / 7429) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0129
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((11520 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (5 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((11520 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ))))) =
            (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((11520 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((11520 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((11520 : ℝ) / 7429) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((11520 : ℚ) / 7429) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((11520 : ℝ) / 7429))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((11520 : ℝ) / 7429)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((11520 : ℝ) / 7429)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((11520 : ℚ) / 7429) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 11 ({3} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 11 ({3} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 7 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa (7 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 1) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa (7 * 1) ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa (7 * 1) ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa (7 * 1) ({3} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa (7 * 1) ({3} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((11520 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((11520 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa (7 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (7 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((11520 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((11520 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa (7 * s) ({3} : Finset ℕ))))) ≤ (7 : ℚ) * (Psi M (D / 7 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (7 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((11520 : ℚ) / 7429) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0131
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((11520 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (7 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((11520 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa (7 * s) ({3} : Finset ℕ))))) =
            (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((11520 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((11520 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa (7 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((11520 : ℝ) / 7429) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((11520 : ℚ) / 7429) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((11520 : ℝ) / 7429))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((11520 : ℝ) / 7429)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((11520 : ℝ) / 7429)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((11520 : ℚ) / 7429) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 11 ({3} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 11 ({3} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 13 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa (13 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 1) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa (13 * 1) ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa (13 * 1) ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa (13 * 1) ({3} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa (13 * 1) ({3} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((11520 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((11520 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa (13 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (13 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((11520 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((11520 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa (13 * s) ({3} : Finset ℕ))))) ≤ (13 : ℚ) * (Psi M (D / 13 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (13 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((11520 : ℚ) / 7429) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0133
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((11520 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (13 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((11520 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa (13 * s) ({3} : Finset ℕ))))) =
            (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((11520 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((11520 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa (13 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((11520 : ℝ) / 7429) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((11520 : ℚ) / 7429) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((11520 : ℝ) / 7429))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((11520 : ℝ) / 7429)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((11520 : ℝ) / 7429)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((11520 : ℚ) / 7429) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 11 ({3} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 11 ({3} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa (29 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((11520 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((11520 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa (29 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (29 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((11520 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((11520 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa (29 * s) ({3} : Finset ℕ))))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((11520 : ℚ) / 7429) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0135
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((11520 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (29 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((11520 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((11520 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa (29 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((11520 : ℝ) / 7429) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((11520 : ℚ) / 7429) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((11520 : ℝ) / 7429))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((11520 : ℝ) / 7429)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((11520 : ℝ) / 7429)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((11520 : ℚ) / 7429) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
  · have hfL3 : 2 ≤ D.factorization 3 := by omega
    have ht0 : (((12480 : ℚ) / 7429) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => (if p = 3 then 2 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) (by
        intro p hp
        rw [hS] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · show (2 : ℕ) ≤ D.factorization 3
          exact hfL3
        · show (1 : ℕ) ≤ D.factorization 17
          exact hf17
        · show (1 : ℕ) ≤ D.factorization 19
          exact hf19
        · show (1 : ℕ) ≤ D.factorization 23
          exact hf23)
      rw [hS] at hprod
      have heval : (∏ p ∈ ({3, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => (if p = 3 then 2 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((12480 : ℚ) / 7429) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl | rfl | rfl | rfl
    · have hBle1 : ∀ s ∈ ({11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hA1 : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((12480 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((12480 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (5 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((12480 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((12480 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((12480 : ℚ) / 7429) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0130
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((12480 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((12480 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) =
            (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((12480 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((12480 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((12480 : ℝ) / 7429) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((12480 : ℚ) / 7429) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((12480 : ℝ) / 7429))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((12480 : ℝ) / 7429)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((12480 : ℝ) / 7429)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((12480 : ℚ) / 7429) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 7 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa (7 * 1) (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa (7 * 1) (∅ : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hA1 : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((12480 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((12480 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (7 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((12480 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((12480 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) ≤ (7 : ℚ) * (Psi M (D / 7 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (7 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((12480 : ℚ) / 7429) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0132
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((12480 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (7 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((12480 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) =
            (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((12480 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((12480 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((12480 : ℝ) / 7429) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((12480 : ℚ) / 7429) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((12480 : ℝ) / 7429))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((12480 : ℝ) / 7429)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((12480 : ℝ) / 7429)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((12480 : ℚ) / 7429) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 13 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa (13 * 1) (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa (13 * 1) (∅ : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hA1 : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((12480 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((12480 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (13 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((12480 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((12480 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) ≤ (13 : ℚ) * (Psi M (D / 13 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (13 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((12480 : ℚ) / 7429) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0134
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((12480 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (13 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((12480 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) =
            (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((12480 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((12480 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((12480 : ℝ) / 7429) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((12480 : ℚ) / 7429) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((12480 : ℝ) / 7429))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((12480 : ℝ) / 7429)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((12480 : ℝ) / 7429)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((12480 : ℚ) / 7429) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((12480 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((12480 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (29 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((12480 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((12480 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((12480 : ℚ) / 7429) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0136
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((12480 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((12480 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((12480 : ℚ) / 7429) - w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((12480 : ℝ) / 7429) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((12480 : ℚ) / 7429) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((12480 : ℝ) / 7429))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((12480 : ℝ) / 7429)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((12480 : ℝ) / 7429)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((12480 : ℚ) / 7429) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]






open Finset

set_option maxHeartbeats 6400000 in
theorem w19gapB_nq_24 {M q D : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaB M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hqmem : q ∈ w12QsB)
    (hqD : ¬ q ∣ D) (hS : D.primeFactors = ({11, 17, 19, 23} : Finset ℕ)) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDM : D ∣ M := by
    have hcop : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
    exact hcop.dvd_of_dvd_mul_right hDdvdMq
  have hR0val : (3 * 3 * 3 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((3 * 3 * 3 : ℕ)).primeFactors = ({3} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 3 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 3, 9, 27} ⊆ ((3 * 3 * 3 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (3 * 3 * 3 : ℕ) ∣ M / D := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hDM) hD0).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hDM]
    show ((3 * 3 * 3 : ℕ)).factorization p ≤ M.factorization p - D.factorization p
    by_cases hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((3 * 3 * 3 : ℕ)).factorization 3 = 3 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 3 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 3 ≤ M.factorization 3 := (le_trans (by norm_num) (w20_betaB_min3 hβ))
        omega
      · have h1 : ((3 * 3 * 3 : ℕ)).factorization 11 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((3 * 3 * 3 : ℕ)).factorization 17 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((3 * 3 * 3 : ℕ)).factorization 19 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((3 * 3 * 3 : ℕ)).factorization 23 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have hp19 : p ≠ 19 := by intro h; subst h; exact hpPV (by decide)
      have hp23 : p ≠ 23 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((3 * 3 * 3 : ℕ)).factorization p = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp11, hp17, hp19, hp23]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (3 * 3 * 3 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((3 * 3 * 3 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
    rw [hR0pf] at h1
    have h2 : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpD, hDne⟩
    rw [hS] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl <;> rcases h2 with h | h | h | h <;> norm_num at h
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
  have hfam2 : (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (3 * 3 * 3 : ℕ)) (X := D) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((3 * 3 * 3 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((3 * 3 * 3 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((3 * 3 * 3 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((3 * 3 * 3 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) - (D : ℚ) * I D := by
      rw [← hsplit]
      ring
    linarith [h, h4, hσ]
  have hfam1 : (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 : ℕ)).divisors, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D / q + 1) : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (3 * 3 * 3 : ℕ)) (X := D / q) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((3 * 3 * 3 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D / q), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((3 * 3 * 3 : ℕ)).divisors, (s : ℚ) *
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
  have ht0 : (((103680 : ℚ) / 81719) : ℚ) ≤ I D := by
    have hprod := w20_prod_f_le_I hDne (L := (fun p => (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) (by
      intro p hp
      rw [hS] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show (1 : ℕ) ≤ D.factorization 11
        exact hf11
      · show (1 : ℕ) ≤ D.factorization 17
        exact hf17
      · show (1 : ℕ) ≤ D.factorization 19
        exact hf19
      · show (1 : ℕ) ≤ D.factorization 23
        exact hf23)
    rw [hS] at hprod
    have heval : (∏ p ∈ ({11, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
        ((103680 : ℚ) / 81719) := by
      norm_num [Finset.prod_insert, Finset.sum_range_succ]
    exact le_trans (le_of_eq heval.symm) hprod
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl
  · have hBle1 : ∀ s ∈ ({3, 9} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 3 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 9 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 9 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
    have hBle2 : ∀ s ∈ ({1, 3} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (5 * 3) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (5 * 3) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
    have hA1 : (∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (((103680 : ℚ) / 81719) - w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((103680 : ℚ) / 81719) - w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (5 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (((103680 : ℚ) / 81719) - w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((103680 : ℚ) / 81719) - w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((103680 : ℚ) / 81719) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0137
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (((103680 : ℚ) / 81719) - w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((103680 : ℚ) / 81719) - w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (((103680 : ℚ) / 81719) - w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((103680 : ℚ) / 81719) - w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((103680 : ℝ) / 81719) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((103680 : ℚ) / 81719) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((103680 : ℝ) / 81719))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((103680 : ℝ) / 81719)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((103680 : ℝ) / 81719)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((103680 : ℚ) / 81719) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 9} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 3 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 9 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 9 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
    have hBle2 : ∀ s ∈ ({1, 3} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 7 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (7 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (7 * 1) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (7 * 3) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (7 * 3) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
    have hA1 : (∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (((103680 : ℚ) / 81719) - w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((103680 : ℚ) / 81719) - w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (7 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (((103680 : ℚ) / 81719) - w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((103680 : ℚ) / 81719) - w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) ≤ (7 : ℚ) * (Psi M (D / 7 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (7 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((103680 : ℚ) / 81719) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0138
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (((103680 : ℚ) / 81719) - w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (7 : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((103680 : ℚ) / 81719) - w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (((103680 : ℚ) / 81719) - w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((103680 : ℚ) / 81719) - w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((103680 : ℝ) / 81719) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((103680 : ℚ) / 81719) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((103680 : ℝ) / 81719))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((103680 : ℝ) / 81719)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((103680 : ℝ) / 81719)) + 1 / 1000) ≤
        (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((103680 : ℚ) / 81719) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 9} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 3 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 9 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 9 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
    have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 13 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (13 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (13 * 1) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
    have hA1 : (∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (((103680 : ℚ) / 81719) - w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((103680 : ℚ) / 81719) - w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (13 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (((103680 : ℚ) / 81719) - w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((103680 : ℚ) / 81719) - w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) ≤ (13 : ℚ) * (Psi M (D / 13 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (13 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((103680 : ℚ) / 81719) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0139
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (((103680 : ℚ) / 81719) - w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (13 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((103680 : ℚ) / 81719) - w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (((103680 : ℚ) / 81719) - w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((103680 : ℚ) / 81719) - w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((103680 : ℝ) / 81719) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((103680 : ℚ) / 81719) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((103680 : ℝ) / 81719))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((103680 : ℝ) / 81719)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((103680 : ℝ) / 81719)) + 1 / 1000) ≤
        (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((103680 : ℚ) / 81719) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 9} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 3 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 9 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 9 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
    have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
    
    have hA1 : (∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (((103680 : ℚ) / 81719) - w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((103680 : ℚ) / 81719) - w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (29 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (((103680 : ℚ) / 81719) - w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((103680 : ℚ) / 81719) - w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
      have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((103680 : ℚ) / 81719) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0140
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (((103680 : ℚ) / 81719) - w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * (0 : ℚ)) =
          (D : ℚ) * (∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (((103680 : ℚ) / 81719) - w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((103680 : ℚ) / 81719) - w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((103680 : ℝ) / 81719) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((103680 : ℚ) / 81719) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((103680 : ℝ) / 81719))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((103680 : ℝ) / 81719)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((103680 : ℝ) / 81719)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((103680 : ℚ) / 81719) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]

set_option maxHeartbeats 6400000 in
theorem w19gapB_nq_25 {M q D : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaB M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hqmem : q ∈ w12QsB)
    (hqD : ¬ q ∣ D) (hS : D.primeFactors = ({3, 11, 17, 19, 23} : Finset ℕ)) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDM : D ∣ M := by
    have hcop : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
    exact hcop.dvd_of_dvd_mul_right hDdvdMq
  have hR0val : (1 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((1 : ℕ)).primeFactors = (∅ : Finset ℕ) := by simp
  have hDivList : {1} ⊆ ((1 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (1 : ℕ) ∣ M / D := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hDM) hD0).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hDM]
    show ((1 : ℕ)).factorization p ≤ M.factorization p - D.factorization p
    by_cases hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((1 : ℕ)).factorization 3 = 0 := by simp
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((1 : ℕ)).factorization 11 = 0 := by simp
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((1 : ℕ)).factorization 17 = 0 := by simp
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((1 : ℕ)).factorization 19 = 0 := by simp
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((1 : ℕ)).factorization 23 = 0 := by simp
        rw [h1]
        exact Nat.zero_le _
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have hp19 : p ≠ 19 := by intro h; subst h; exact hpPV (by decide)
      have hp23 : p ≠ 23 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((1 : ℕ)).factorization p = 0 := by simp
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (1 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR _
    have h1 : p ∈ ((1 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
    rw [hR0pf] at h1
    simp at h1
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
  have hfam2 : (D : ℚ) * (∑ s ∈ ((1 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (1 : ℕ)) (X := D) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((1 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((1 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((1 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((1 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((1 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((1 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) - (D : ℚ) * I D := by
      rw [← hsplit]
      ring
    linarith [h, h4, hσ]
  have hfam1 : (D : ℚ) * (∑ s ∈ ((1 : ℕ)).divisors, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D / q + 1) : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (1 : ℕ)) (X := D / q) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((1 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D / q), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((1 : ℕ)).divisors, (s : ℚ) *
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
    have ht0 : (((138240 : ℚ) / 81719) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))))) (by
        intro p hp
        rw [hS] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 3
          exact hf3
        · show (1 : ℕ) ≤ D.factorization 11
          exact hf11
        · show (1 : ℕ) ≤ D.factorization 17
          exact hf17
        · show (1 : ℕ) ≤ D.factorization 19
          exact hf19
        · show (1 : ℕ) ≤ D.factorization 23
          exact hf23)
      rw [hS] at hprod
      have heval : (∏ p ∈ ({3, 11, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((138240 : ℚ) / 81719) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl | rfl | rfl | rfl
    · have hBle1 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) ({3} : Finset ℕ) s := by
        intro s hs
        fin_cases hs
      
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) ({3} : Finset ℕ) (5 * s) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 1) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa (5 * 1) ({3} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa (5 * 1) ({3} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hA1 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((138240 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) ({3} : Finset ℕ) s)) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((138240 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) ({3} : Finset ℕ) (5 * s))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (5 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((138240 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) ({3} : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((1 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((138240 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) ({3} : Finset ℕ) (5 * s)))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((1 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((138240 : ℚ) / 81719) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0141
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((0 : ℚ) + (5 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((138240 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) ({3} : Finset ℕ) (5 * s)))) =
            (D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((138240 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) ({3} : Finset ℕ) s)) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((138240 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) ({3} : Finset ℕ) (5 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((138240 : ℝ) / 81719) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((138240 : ℚ) / 81719) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((138240 : ℝ) / 81719))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((138240 : ℝ) / 81719)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((138240 : ℝ) / 81719)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((138240 : ℚ) / 81719) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) ({3} : Finset ℕ) s := by
        intro s hs
        fin_cases hs
      
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 7 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) ({3} : Finset ℕ) (7 * s) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 1) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa (7 * 1) ({3} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa (7 * 1) ({3} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hA1 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((138240 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) ({3} : Finset ℕ) s)) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((138240 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) ({3} : Finset ℕ) (7 * s))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (7 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((138240 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) ({3} : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((1 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((138240 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) ({3} : Finset ℕ) (7 * s)))) ≤ (7 : ℚ) * (Psi M (D / 7 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((1 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (7 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((138240 : ℚ) / 81719) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0143
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((0 : ℚ) + (7 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((138240 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) ({3} : Finset ℕ) (7 * s)))) =
            (D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((138240 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) ({3} : Finset ℕ) s)) + (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((138240 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) ({3} : Finset ℕ) (7 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((138240 : ℝ) / 81719) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((138240 : ℚ) / 81719) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((138240 : ℝ) / 81719))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((138240 : ℝ) / 81719)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((138240 : ℝ) / 81719)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((138240 : ℚ) / 81719) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) ({3} : Finset ℕ) s := by
        intro s hs
        fin_cases hs
      
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 13 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) ({3} : Finset ℕ) (13 * s) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 1) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa (13 * 1) ({3} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa (13 * 1) ({3} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hA1 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((138240 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) ({3} : Finset ℕ) s)) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((138240 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) ({3} : Finset ℕ) (13 * s))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (13 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((138240 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) ({3} : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((1 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((138240 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) ({3} : Finset ℕ) (13 * s)))) ≤ (13 : ℚ) * (Psi M (D / 13 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((1 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (13 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((138240 : ℚ) / 81719) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0145
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((0 : ℚ) + (13 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((138240 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) ({3} : Finset ℕ) (13 * s)))) =
            (D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((138240 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) ({3} : Finset ℕ) s)) + (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((138240 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) ({3} : Finset ℕ) (13 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((138240 : ℝ) / 81719) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((138240 : ℚ) / 81719) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((138240 : ℝ) / 81719))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((138240 : ℝ) / 81719)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((138240 : ℝ) / 81719)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((138240 : ℚ) / 81719) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) ({3} : Finset ℕ) s := by
        intro s hs
        fin_cases hs
      
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) ({3} : Finset ℕ) (29 * s) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 1) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa (29 * 1) ({3} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa (29 * 1) ({3} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hA1 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((138240 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) ({3} : Finset ℕ) s)) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((138240 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) ({3} : Finset ℕ) (29 * s))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (29 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((138240 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) ({3} : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((1 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((138240 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) ({3} : Finset ℕ) (29 * s)))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((1 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((138240 : ℚ) / 81719) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0147
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((0 : ℚ) + (29 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((138240 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) ({3} : Finset ℕ) (29 * s)))) =
            (D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((138240 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) ({3} : Finset ℕ) s)) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((138240 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) ({3} : Finset ℕ) (29 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((138240 : ℝ) / 81719) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((138240 : ℚ) / 81719) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((138240 : ℝ) / 81719))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((138240 : ℝ) / 81719)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((138240 : ℝ) / 81719)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((138240 : ℚ) / 81719) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
  · have hfL3 : 2 ≤ D.factorization 3 := by omega
    have ht0 : (((149760 : ℚ) / 81719) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))))) (by
        intro p hp
        rw [hS] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · show (2 : ℕ) ≤ D.factorization 3
          exact hfL3
        · show (1 : ℕ) ≤ D.factorization 11
          exact hf11
        · show (1 : ℕ) ≤ D.factorization 17
          exact hf17
        · show (1 : ℕ) ≤ D.factorization 19
          exact hf19
        · show (1 : ℕ) ≤ D.factorization 23
          exact hf23)
      rw [hS] at hprod
      have heval : (∏ p ∈ ({3, 11, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((149760 : ℚ) / 81719) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl | rfl | rfl | rfl
    · have hBle1 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) (∅ : Finset ℕ) s := by
        intro s hs
        fin_cases hs
      
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) (∅ : Finset ℕ) (5 * s) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hA1 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((149760 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) (∅ : Finset ℕ) s)) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((149760 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) (∅ : Finset ℕ) (5 * s))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (5 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((149760 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) (∅ : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((1 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((149760 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) (∅ : Finset ℕ) (5 * s)))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((1 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((149760 : ℚ) / 81719) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0142
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((0 : ℚ) + (5 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((149760 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) (∅ : Finset ℕ) (5 * s)))) =
            (D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((149760 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) (∅ : Finset ℕ) s)) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((149760 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) (∅ : Finset ℕ) (5 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((149760 : ℝ) / 81719) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((149760 : ℚ) / 81719) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((149760 : ℝ) / 81719))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((149760 : ℝ) / 81719)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((149760 : ℝ) / 81719)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((149760 : ℚ) / 81719) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) (∅ : Finset ℕ) s := by
        intro s hs
        fin_cases hs
      
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 7 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) (∅ : Finset ℕ) (7 * s) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa (7 * 1) (∅ : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa (7 * 1) (∅ : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hA1 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((149760 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) (∅ : Finset ℕ) s)) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((149760 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) (∅ : Finset ℕ) (7 * s))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (7 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((149760 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) (∅ : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((1 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((149760 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) (∅ : Finset ℕ) (7 * s)))) ≤ (7 : ℚ) * (Psi M (D / 7 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((1 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (7 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((149760 : ℚ) / 81719) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0144
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((0 : ℚ) + (7 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((149760 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) (∅ : Finset ℕ) (7 * s)))) =
            (D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((149760 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) (∅ : Finset ℕ) s)) + (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((149760 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) (∅ : Finset ℕ) (7 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((149760 : ℝ) / 81719) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((149760 : ℚ) / 81719) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((149760 : ℝ) / 81719))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((149760 : ℝ) / 81719)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((149760 : ℝ) / 81719)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((149760 : ℚ) / 81719) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) (∅ : Finset ℕ) s := by
        intro s hs
        fin_cases hs
      
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 13 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) (∅ : Finset ℕ) (13 * s) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa (13 * 1) (∅ : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa (13 * 1) (∅ : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hA1 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((149760 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) (∅ : Finset ℕ) s)) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((149760 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) (∅ : Finset ℕ) (13 * s))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (13 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((149760 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) (∅ : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((1 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((149760 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) (∅ : Finset ℕ) (13 * s)))) ≤ (13 : ℚ) * (Psi M (D / 13 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((1 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (13 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((149760 : ℚ) / 81719) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0146
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((0 : ℚ) + (13 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((149760 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) (∅ : Finset ℕ) (13 * s)))) =
            (D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((149760 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) (∅ : Finset ℕ) s)) + (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((149760 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) (∅ : Finset ℕ) (13 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((149760 : ℝ) / 81719) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((149760 : ℚ) / 81719) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((149760 : ℝ) / 81719))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((149760 : ℝ) / 81719)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((149760 : ℝ) / 81719)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((149760 : ℚ) / 81719) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) (∅ : Finset ℕ) s := by
        intro s hs
        fin_cases hs
      
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) (∅ : Finset ℕ) (29 * s) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa (29 * 1) (∅ : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa (29 * 1) (∅ : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hA1 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((149760 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) (∅ : Finset ℕ) s)) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((149760 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) (∅ : Finset ℕ) (29 * s))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (29 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((149760 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) (∅ : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((1 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((149760 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) (∅ : Finset ℕ) (29 * s)))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((1 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((149760 : ℚ) / 81719) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0148
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((0 : ℚ) + (29 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((149760 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) (∅ : Finset ℕ) (29 * s)))) =
            (D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((149760 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) (∅ : Finset ℕ) s)) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((149760 : ℚ) / 81719) - w20Bval ({3, 11, 17, 19, 23} : Finset ℕ) (∅ : Finset ℕ) (29 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((149760 : ℝ) / 81719) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((149760 : ℚ) / 81719) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((149760 : ℝ) / 81719))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((149760 : ℝ) / 81719)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((149760 : ℝ) / 81719)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((149760 : ℚ) / 81719) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]

end Erdos470
