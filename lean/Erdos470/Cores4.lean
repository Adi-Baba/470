import Erdos470.StepCost53h0
import Erdos470.StepCost53h1
import Mathlib.Tactic

namespace Erdos470





open Finset

set_option maxHeartbeats 6400000 in
theorem w19gapA_nq_12 {M q D : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hqmem : q ∈ w12QsA)
    (hqD : ¬ q ∣ D) (hS : D.primeFactors = ({3, 7, 17} : Finset ℕ)) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDM : D ∣ M := by
    have hcop : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
    exact hcop.dvd_of_dvd_mul_right hDdvdMq
  have hR0val : (11 * 13 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((11 * 13 : ℕ)).primeFactors = ({11, 13} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 11 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 13 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 11, 13, 143} ⊆ ((11 * 13 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (11 * 13 : ℕ) ∣ M / D := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hDM) hD0).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hDM]
    show ((11 * 13 : ℕ)).factorization p ≤ M.factorization p - D.factorization p
    by_cases hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((11 * 13 : ℕ)).factorization 3 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((11 * 13 : ℕ)).factorization 7 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((11 * 13 : ℕ)).factorization 11 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 11 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 11 := (w20_betaA_min11 hβ)
        omega
      · have h1 : ((11 * 13 : ℕ)).factorization 13 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 13 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 13 := (w20_betaA_min13 hβ)
        omega
      · have h1 : ((11 * 13 : ℕ)).factorization 17 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp7 : p ≠ 7 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp13 : p ≠ 13 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((11 * 13 : ℕ)).factorization p = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp7, hp11, hp13, hp17]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (11 * 13 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((11 * 13 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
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
  have hf17 : 1 ≤ D.factorization 17 := by
    have hmem : 17 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd17 : 17 ∣ D := by
    have h1 : (17 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf17
    simpa using h1
  have hfam2 : (D : ℚ) * (∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (11 * 13 : ℕ)) (X := D) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((11 * 13 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((11 * 13 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((11 * 13 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((11 * 13 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((11 * 13 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) - (D : ℚ) * I D := by
      rw [← hsplit]
      ring
    linarith [h, h4, hσ]
  have hfam1 : (D : ℚ) * (∑ s ∈ ((11 * 13 : ℕ)).divisors, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D / q + 1) : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (11 * 13 : ℕ)) (X := D / q) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((11 * 13 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D / q), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((11 * 13 : ℕ)).divisors, (s : ℚ) *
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
    have ht0 : (((192 : ℚ) / 119) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => (if p = 3 then 1 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) (by
        intro p hp
        rw [hS] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 3
          exact hf3
        · show (1 : ℕ) ≤ D.factorization 7
          exact hf7
        · show (1 : ℕ) ≤ D.factorization 17
          exact hf17)
      rw [hS] at hprod
      have heval : (∏ p ∈ ({3, 7, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => (if p = 3 then 1 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((192 : ℚ) / 119) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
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
          · show e.factorization 17 ≤ w20Kappa 11 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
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
          · show e.factorization 17 ≤ w20Kappa 13 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ)) := by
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
          · show e.factorization 17 ≤ w20Kappa (5 * 1) ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (5 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ))))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 119) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0169
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (5 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ))))) =
            (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((192 : ℝ) / 119) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((192 : ℚ) / 119) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 119))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((192 : ℝ) / 119)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 119)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 119) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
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
          · show e.factorization 17 ≤ w20Kappa 11 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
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
          · show e.factorization 17 ≤ w20Kappa 13 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 19 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (19 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (19 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (19 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (19 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (19 * s) ({3} : Finset ℕ))))) ≤ (19 : ℚ) * (Psi M (D / 19 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (19 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 119) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0171
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (19 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (19 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (19 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((192 : ℝ) / 119) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((192 : ℚ) / 119) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 119))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((192 : ℝ) / 119)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 119)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 119) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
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
          · show e.factorization 17 ≤ w20Kappa 11 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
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
          · show e.factorization 17 ≤ w20Kappa 13 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 23 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (23 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (23 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (23 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (23 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (23 * s) ({3} : Finset ℕ))))) ≤ (23 : ℚ) * (Psi M (D / 23 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (23 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 119) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0173
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (23 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (23 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (23 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((192 : ℝ) / 119) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((192 : ℚ) / 119) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 119))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((192 : ℝ) / 119)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 119)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 119) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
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
          · show e.factorization 17 ≤ w20Kappa 11 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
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
          · show e.factorization 17 ≤ w20Kappa 13 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (29 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (29 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (29 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (29 * s) ({3} : Finset ℕ))))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 119) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0175
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (29 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (29 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((192 : ℝ) / 119) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((192 : ℚ) / 119) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 119))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((192 : ℝ) / 119)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 119)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 119) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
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
          · show e.factorization 17 ≤ w20Kappa 11 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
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
          · show e.factorization 17 ≤ w20Kappa 13 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 31 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (31 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (31 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (31 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (31 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (31 * s) ({3} : Finset ℕ))))) ≤ (31 : ℚ) * (Psi M (D / 31 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (31 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 119) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0177
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (31 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (31 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (31 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((192 : ℝ) / 119) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((192 : ℚ) / 119) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 119))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((192 : ℝ) / 119)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 119)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 119) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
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
          · show e.factorization 17 ≤ w20Kappa 11 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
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
          · show e.factorization 17 ≤ w20Kappa 13 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 37 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (37 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (37 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (37 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (37 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (37 * s) ({3} : Finset ℕ))))) ≤ (37 : ℚ) * (Psi M (D / 37 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (37 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 119) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0179
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (37 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (37 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (37 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((192 : ℝ) / 119) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((192 : ℚ) / 119) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 119))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((192 : ℝ) / 119)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 119)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 119) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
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
          · show e.factorization 17 ≤ w20Kappa 11 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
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
          · show e.factorization 17 ≤ w20Kappa 13 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 41 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (41 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (41 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (41 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (41 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (41 * s) ({3} : Finset ℕ))))) ≤ (41 : ℚ) * (Psi M (D / 41 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (41 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 119) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0181
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (41 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (41 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (41 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((192 : ℝ) / 119) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((192 : ℚ) / 119) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 119))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((192 : ℝ) / 119)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 119)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 119) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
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
          · show e.factorization 17 ≤ w20Kappa 11 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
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
          · show e.factorization 17 ≤ w20Kappa 13 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 43 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (43 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (43 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (43 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (43 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (43 * s) ({3} : Finset ℕ))))) ≤ (43 : ℚ) * (Psi M (D / 43 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (43 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 119) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0183
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (43 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (43 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (43 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((192 : ℝ) / 119) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((192 : ℚ) / 119) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 119))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((192 : ℝ) / 119)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 119)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 119) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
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
          · show e.factorization 17 ≤ w20Kappa 11 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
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
          · show e.factorization 17 ≤ w20Kappa 13 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 47 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (47 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (47 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (47 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (47 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (47 * s) ({3} : Finset ℕ))))) ≤ (47 : ℚ) * (Psi M (D / 47 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (47 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 119) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0185
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (47 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (47 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (47 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((192 : ℝ) / 119) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((192 : ℚ) / 119) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 119))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((192 : ℝ) / 119)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 119)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 119) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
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
          · show e.factorization 17 ≤ w20Kappa 11 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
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
          · show e.factorization 17 ≤ w20Kappa 13 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 53 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (53 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (53 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (53 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (53 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (53 * s) ({3} : Finset ℕ))))) ≤ (53 : ℚ) * (Psi M (D / 53 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (53 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 119) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0187
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (53 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (53 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (53 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((192 : ℝ) / 119) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((192 : ℚ) / 119) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 119))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((192 : ℝ) / 119)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 119)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 119) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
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
          · show e.factorization 17 ≤ w20Kappa 11 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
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
          · show e.factorization 17 ≤ w20Kappa 13 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 59 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (59 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (59 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (59 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (59 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (59 * s) ({3} : Finset ℕ))))) ≤ (59 : ℚ) * (Psi M (D / 59 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (59 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 119) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0189
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (59 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (59 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (59 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((192 : ℝ) / 119) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((192 : ℚ) / 119) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 119))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((192 : ℝ) / 119)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 119)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 119) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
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
          · show e.factorization 17 ≤ w20Kappa 11 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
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
          · show e.factorization 17 ≤ w20Kappa 13 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 61 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (61 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (61 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (61 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (61 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (61 * s) ({3} : Finset ℕ))))) ≤ (61 : ℚ) * (Psi M (D / 61 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (61 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 119) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0191
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (61 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (61 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (61 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((192 : ℝ) / 119) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((192 : ℚ) / 119) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 119))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((192 : ℝ) / 119)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 119)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 119) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
  · have hfL3 : 2 ≤ D.factorization 3 := by omega
    have ht0 : (((208 : ℚ) / 119) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => (if p = 3 then 2 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) (by
        intro p hp
        rw [hS] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · show (2 : ℕ) ≤ D.factorization 3
          exact hfL3
        · show (1 : ℕ) ≤ D.factorization 7
          exact hf7
        · show (1 : ℕ) ≤ D.factorization 17
          exact hf17)
      rw [hS] at hprod
      have heval : (∏ p ∈ ({3, 7, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => (if p = 3 then 2 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((208 : ℚ) / 119) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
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
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)) := by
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
          · show e.factorization 17 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (5 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((208 : ℚ) / 119) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0170
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) =
            (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((208 : ℝ) / 119) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((208 : ℚ) / 119) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((208 : ℝ) / 119))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((208 : ℝ) / 119)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((208 : ℝ) / 119)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((208 : ℚ) / 119) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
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
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 19 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (19 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (19 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ))))) ≤ (19 : ℚ) * (Psi M (D / 19 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (19 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((208 : ℚ) / 119) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0172
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (19 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (19 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((208 : ℝ) / 119) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((208 : ℚ) / 119) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((208 : ℝ) / 119))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((208 : ℝ) / 119)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((208 : ℝ) / 119)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((208 : ℚ) / 119) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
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
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 23 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (23 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (23 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ))))) ≤ (23 : ℚ) * (Psi M (D / 23 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (23 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((208 : ℚ) / 119) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0174
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (23 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (23 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((208 : ℝ) / 119) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((208 : ℚ) / 119) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((208 : ℝ) / 119))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((208 : ℝ) / 119)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((208 : ℝ) / 119)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((208 : ℚ) / 119) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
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
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (29 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((208 : ℚ) / 119) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0176
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((208 : ℝ) / 119) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((208 : ℚ) / 119) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((208 : ℝ) / 119))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((208 : ℝ) / 119)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((208 : ℝ) / 119)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((208 : ℚ) / 119) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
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
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 31 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (31 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (31 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ))))) ≤ (31 : ℚ) * (Psi M (D / 31 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (31 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((208 : ℚ) / 119) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0178
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (31 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (31 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((208 : ℝ) / 119) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((208 : ℚ) / 119) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((208 : ℝ) / 119))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((208 : ℝ) / 119)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((208 : ℝ) / 119)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((208 : ℚ) / 119) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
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
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 37 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (37 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (37 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ))))) ≤ (37 : ℚ) * (Psi M (D / 37 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (37 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((208 : ℚ) / 119) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0180
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (37 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (37 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((208 : ℝ) / 119) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((208 : ℚ) / 119) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((208 : ℝ) / 119))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((208 : ℝ) / 119)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((208 : ℝ) / 119)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((208 : ℚ) / 119) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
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
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 41 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (41 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (41 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ))))) ≤ (41 : ℚ) * (Psi M (D / 41 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (41 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((208 : ℚ) / 119) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0182
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (41 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (41 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((208 : ℝ) / 119) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((208 : ℚ) / 119) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((208 : ℝ) / 119))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((208 : ℝ) / 119)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((208 : ℝ) / 119)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((208 : ℚ) / 119) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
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
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 43 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (43 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (43 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ))))) ≤ (43 : ℚ) * (Psi M (D / 43 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (43 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((208 : ℚ) / 119) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0184
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (43 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (43 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((208 : ℝ) / 119) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((208 : ℚ) / 119) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((208 : ℝ) / 119))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((208 : ℝ) / 119)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((208 : ℝ) / 119)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((208 : ℚ) / 119) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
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
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 47 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (47 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (47 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ))))) ≤ (47 : ℚ) * (Psi M (D / 47 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (47 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((208 : ℚ) / 119) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0186
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (47 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (47 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((208 : ℝ) / 119) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((208 : ℚ) / 119) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((208 : ℝ) / 119))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((208 : ℝ) / 119)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((208 : ℝ) / 119)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((208 : ℚ) / 119) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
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
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 53 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (53 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (53 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ))))) ≤ (53 : ℚ) * (Psi M (D / 53 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (53 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((208 : ℚ) / 119) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0188
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (53 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (53 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((208 : ℝ) / 119) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((208 : ℚ) / 119) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((208 : ℝ) / 119))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((208 : ℝ) / 119)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((208 : ℝ) / 119)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((208 : ℚ) / 119) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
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
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 59 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (59 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (59 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ))))) ≤ (59 : ℚ) * (Psi M (D / 59 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (59 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((208 : ℚ) / 119) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0190
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (59 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (59 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((208 : ℝ) / 119) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((208 : ℚ) / 119) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((208 : ℝ) / 119))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((208 : ℝ) / 119)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((208 : ℝ) / 119)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((208 : ℚ) / 119) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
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
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 61 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (61 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (61 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ))))) ≤ (61 : ℚ) * (Psi M (D / 61 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (61 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((208 : ℚ) / 119) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0192
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (61 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (61 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 119) - w20Fprod ({3, 7, 17} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((208 : ℝ) / 119) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((208 : ℚ) / 119) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((208 : ℝ) / 119))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((208 : ℝ) / 119)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((208 : ℝ) / 119)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((208 : ℚ) / 119) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]

set_option maxHeartbeats 6400000 in
theorem w19gapA_nq_13 {M q D : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hqmem : q ∈ w12QsA)
    (hqD : ¬ q ∣ D) (hS : D.primeFactors = ({3, 11, 13} : Finset ℕ)) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDM : D ∣ M := by
    have hcop : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
    exact hcop.dvd_of_dvd_mul_right hDdvdMq
  have hR0val : (7 * 17 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((7 * 17 : ℕ)).primeFactors = ({7, 17} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 7 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 17 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 7, 17, 119} ⊆ ((7 * 17 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (7 * 17 : ℕ) ∣ M / D := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hDM) hD0).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hDM]
    show ((7 * 17 : ℕ)).factorization p ≤ M.factorization p - D.factorization p
    by_cases hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((7 * 17 : ℕ)).factorization 3 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((7 * 17 : ℕ)).factorization 7 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 7 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 7 := (w20_betaA_min7 hβ)
        omega
      · have h1 : ((7 * 17 : ℕ)).factorization 11 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((7 * 17 : ℕ)).factorization 13 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((7 * 17 : ℕ)).factorization 17 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 17 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 17 := (w20_betaA_min17 hβ)
        omega
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp7 : p ≠ 7 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp13 : p ≠ 13 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((7 * 17 : ℕ)).factorization p = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp7, hp11, hp13, hp17]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (7 * 17 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((7 * 17 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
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
  have hf13 : 1 ≤ D.factorization 13 := by
    have hmem : 13 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd13 : 13 ∣ D := by
    have h1 : (13 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf13
    simpa using h1
  have hfam2 : (D : ℚ) * (∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (7 * 17 : ℕ)) (X := D) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((7 * 17 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((7 * 17 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((7 * 17 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((7 * 17 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((7 * 17 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) - (D : ℚ) * I D := by
      rw [← hsplit]
      ring
    linarith [h, h4, hσ]
  have hfam1 : (D : ℚ) * (∑ s ∈ ((7 * 17 : ℕ)).divisors, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D / q + 1) : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (7 * 17 : ℕ)) (X := D / q) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((7 * 17 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D / q), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((7 * 17 : ℕ)).divisors, (s : ℚ) *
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
    have ht0 : (((224 : ℚ) / 143) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) (by
        intro p hp
        rw [hS] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 3
          exact hf3
        · show (1 : ℕ) ≤ D.factorization 11
          exact hf11
        · show (1 : ℕ) ≤ D.factorization 13
          exact hf13)
      rw [hS] at hprod
      have heval : (∏ p ∈ ({3, 11, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((224 : ℚ) / 143) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ)) := by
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
          · show e.factorization 13 ≤ w20Kappa (5 * 1) ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (5 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ))))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((224 : ℚ) / 143) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0193
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (5 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ))))) =
            (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((224 : ℝ) / 143) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((224 : ℚ) / 143) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((224 : ℝ) / 143))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((224 : ℝ) / 143)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((224 : ℝ) / 143)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((224 : ℚ) / 143) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 19 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (19 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (19 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (19 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (19 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (19 * s) ({3} : Finset ℕ))))) ≤ (19 : ℚ) * (Psi M (D / 19 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (19 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((224 : ℚ) / 143) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0195
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (19 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (19 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (19 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((224 : ℝ) / 143) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((224 : ℚ) / 143) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((224 : ℝ) / 143))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((224 : ℝ) / 143)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((224 : ℝ) / 143)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((224 : ℚ) / 143) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 23 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (23 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (23 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (23 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (23 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (23 * s) ({3} : Finset ℕ))))) ≤ (23 : ℚ) * (Psi M (D / 23 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (23 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((224 : ℚ) / 143) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0197
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (23 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (23 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (23 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((224 : ℝ) / 143) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((224 : ℚ) / 143) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((224 : ℝ) / 143))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((224 : ℝ) / 143)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((224 : ℝ) / 143)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((224 : ℚ) / 143) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (29 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (29 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (29 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (29 * s) ({3} : Finset ℕ))))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((224 : ℚ) / 143) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0199
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (29 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (29 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((224 : ℝ) / 143) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((224 : ℚ) / 143) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((224 : ℝ) / 143))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((224 : ℝ) / 143)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((224 : ℝ) / 143)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((224 : ℚ) / 143) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 31 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (31 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (31 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (31 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (31 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (31 * s) ({3} : Finset ℕ))))) ≤ (31 : ℚ) * (Psi M (D / 31 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (31 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((224 : ℚ) / 143) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0201
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (31 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (31 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (31 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((224 : ℝ) / 143) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((224 : ℚ) / 143) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((224 : ℝ) / 143))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((224 : ℝ) / 143)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((224 : ℝ) / 143)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((224 : ℚ) / 143) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 37 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (37 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (37 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (37 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (37 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (37 * s) ({3} : Finset ℕ))))) ≤ (37 : ℚ) * (Psi M (D / 37 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (37 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((224 : ℚ) / 143) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0203
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (37 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (37 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (37 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((224 : ℝ) / 143) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((224 : ℚ) / 143) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((224 : ℝ) / 143))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((224 : ℝ) / 143)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((224 : ℝ) / 143)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((224 : ℚ) / 143) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 41 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (41 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (41 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (41 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (41 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (41 * s) ({3} : Finset ℕ))))) ≤ (41 : ℚ) * (Psi M (D / 41 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (41 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((224 : ℚ) / 143) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0205
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (41 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (41 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (41 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((224 : ℝ) / 143) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((224 : ℚ) / 143) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((224 : ℝ) / 143))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((224 : ℝ) / 143)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((224 : ℝ) / 143)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((224 : ℚ) / 143) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 43 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (43 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (43 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (43 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (43 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (43 * s) ({3} : Finset ℕ))))) ≤ (43 : ℚ) * (Psi M (D / 43 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (43 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((224 : ℚ) / 143) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0207
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (43 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (43 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (43 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((224 : ℝ) / 143) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((224 : ℚ) / 143) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((224 : ℝ) / 143))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((224 : ℝ) / 143)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((224 : ℝ) / 143)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((224 : ℚ) / 143) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 47 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (47 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (47 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (47 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (47 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (47 * s) ({3} : Finset ℕ))))) ≤ (47 : ℚ) * (Psi M (D / 47 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (47 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((224 : ℚ) / 143) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0209
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (47 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (47 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (47 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((224 : ℝ) / 143) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((224 : ℚ) / 143) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((224 : ℝ) / 143))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((224 : ℝ) / 143)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((224 : ℝ) / 143)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((224 : ℚ) / 143) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 53 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (53 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (53 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (53 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (53 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (53 * s) ({3} : Finset ℕ))))) ≤ (53 : ℚ) * (Psi M (D / 53 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (53 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((224 : ℚ) / 143) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0211
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (53 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (53 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (53 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((224 : ℝ) / 143) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((224 : ℚ) / 143) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((224 : ℝ) / 143))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((224 : ℝ) / 143)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((224 : ℝ) / 143)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((224 : ℚ) / 143) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 59 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (59 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (59 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (59 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (59 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (59 * s) ({3} : Finset ℕ))))) ≤ (59 : ℚ) * (Psi M (D / 59 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (59 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((224 : ℚ) / 143) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0213
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (59 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (59 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (59 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((224 : ℝ) / 143) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((224 : ℚ) / 143) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((224 : ℝ) / 143))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((224 : ℝ) / 143)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((224 : ℝ) / 143)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((224 : ℚ) / 143) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 61 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (61 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (61 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (61 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (61 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (61 * s) ({3} : Finset ℕ))))) ≤ (61 : ℚ) * (Psi M (D / 61 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (61 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((224 : ℚ) / 143) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0215
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (61 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (61 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 143) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (61 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((224 : ℝ) / 143) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((224 : ℚ) / 143) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((224 : ℝ) / 143))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((224 : ℝ) / 143)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((224 : ℝ) / 143)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((224 : ℚ) / 143) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
  · have hfL3 : 2 ≤ D.factorization 3 := by omega
    have ht0 : (((56 : ℚ) / 33) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) (by
        intro p hp
        rw [hS] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · show (2 : ℕ) ≤ D.factorization 3
          exact hfL3
        · show (1 : ℕ) ≤ D.factorization 11
          exact hf11
        · show (1 : ℕ) ≤ D.factorization 13
          exact hf13)
      rw [hS] at hprod
      have heval : (∏ p ∈ ({3, 11, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((56 : ℚ) / 33) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)) := by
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
          · show e.factorization 13 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (5 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((56 : ℚ) / 33) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0194
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) =
            (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((56 : ℝ) / 33) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((56 : ℚ) / 33) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((56 : ℝ) / 33))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((56 : ℝ) / 33)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((56 : ℝ) / 33)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((56 : ℚ) / 33) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 19 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (19 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (19 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ))))) ≤ (19 : ℚ) * (Psi M (D / 19 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (19 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((56 : ℚ) / 33) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0196
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (19 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (19 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((56 : ℝ) / 33) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((56 : ℚ) / 33) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((56 : ℝ) / 33))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((56 : ℝ) / 33)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((56 : ℝ) / 33)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((56 : ℚ) / 33) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 23 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (23 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (23 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ))))) ≤ (23 : ℚ) * (Psi M (D / 23 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (23 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((56 : ℚ) / 33) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0198
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (23 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (23 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((56 : ℝ) / 33) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((56 : ℚ) / 33) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((56 : ℝ) / 33))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((56 : ℝ) / 33)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((56 : ℝ) / 33)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((56 : ℚ) / 33) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (29 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((56 : ℚ) / 33) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0200
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((56 : ℝ) / 33) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((56 : ℚ) / 33) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((56 : ℝ) / 33))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((56 : ℝ) / 33)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((56 : ℝ) / 33)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((56 : ℚ) / 33) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 31 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (31 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (31 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ))))) ≤ (31 : ℚ) * (Psi M (D / 31 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (31 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((56 : ℚ) / 33) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0202
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (31 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (31 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((56 : ℝ) / 33) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((56 : ℚ) / 33) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((56 : ℝ) / 33))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((56 : ℝ) / 33)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((56 : ℝ) / 33)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((56 : ℚ) / 33) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 37 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (37 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (37 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ))))) ≤ (37 : ℚ) * (Psi M (D / 37 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (37 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((56 : ℚ) / 33) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0204
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (37 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (37 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((56 : ℝ) / 33) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((56 : ℚ) / 33) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((56 : ℝ) / 33))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((56 : ℝ) / 33)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((56 : ℝ) / 33)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((56 : ℚ) / 33) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 41 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (41 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (41 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ))))) ≤ (41 : ℚ) * (Psi M (D / 41 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (41 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((56 : ℚ) / 33) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0206
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (41 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (41 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((56 : ℝ) / 33) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((56 : ℚ) / 33) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((56 : ℝ) / 33))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((56 : ℝ) / 33)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((56 : ℝ) / 33)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((56 : ℚ) / 33) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 43 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (43 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (43 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ))))) ≤ (43 : ℚ) * (Psi M (D / 43 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (43 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((56 : ℚ) / 33) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0208
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (43 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (43 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((56 : ℝ) / 33) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((56 : ℚ) / 33) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((56 : ℝ) / 33))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((56 : ℝ) / 33)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((56 : ℝ) / 33)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((56 : ℚ) / 33) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 47 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (47 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (47 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ))))) ≤ (47 : ℚ) * (Psi M (D / 47 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (47 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((56 : ℚ) / 33) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0210
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (47 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (47 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((56 : ℝ) / 33) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((56 : ℚ) / 33) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((56 : ℝ) / 33))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((56 : ℝ) / 33)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((56 : ℝ) / 33)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((56 : ℚ) / 33) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 53 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (53 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (53 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ))))) ≤ (53 : ℚ) * (Psi M (D / 53 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (53 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((56 : ℚ) / 33) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0212
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (53 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (53 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((56 : ℝ) / 33) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((56 : ℚ) / 33) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((56 : ℝ) / 33))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((56 : ℝ) / 33)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((56 : ℝ) / 33)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((56 : ℚ) / 33) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 59 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (59 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (59 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ))))) ≤ (59 : ℚ) * (Psi M (D / 59 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (59 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((56 : ℚ) / 33) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0214
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (59 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (59 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((56 : ℝ) / 33) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((56 : ℚ) / 33) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((56 : ℝ) / 33))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((56 : ℝ) / 33)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((56 : ℝ) / 33)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((56 : ℚ) / 33) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 61 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (61 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (61 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ))))) ≤ (61 : ℚ) * (Psi M (D / 61 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (61 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((56 : ℚ) / 33) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0216
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (61 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (61 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((56 : ℚ) / 33) - w20Fprod ({3, 11, 13} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((56 : ℝ) / 33) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((56 : ℚ) / 33) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((56 : ℝ) / 33))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((56 : ℝ) / 33)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((56 : ℝ) / 33)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((56 : ℚ) / 33) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]

set_option maxHeartbeats 6400000 in
theorem w19gapA_nq_14 {M q D : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hqmem : q ∈ w12QsA)
    (hqD : ¬ q ∣ D) (hS : D.primeFactors = ({3, 11, 17} : Finset ℕ)) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDM : D ∣ M := by
    have hcop : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
    exact hcop.dvd_of_dvd_mul_right hDdvdMq
  have hR0val : (7 * 13 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((7 * 13 : ℕ)).primeFactors = ({7, 13} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 7 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 13 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 7, 13, 91} ⊆ ((7 * 13 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (7 * 13 : ℕ) ∣ M / D := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hDM) hD0).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hDM]
    show ((7 * 13 : ℕ)).factorization p ≤ M.factorization p - D.factorization p
    by_cases hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((7 * 13 : ℕ)).factorization 3 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((7 * 13 : ℕ)).factorization 7 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 7 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 7 := (w20_betaA_min7 hβ)
        omega
      · have h1 : ((7 * 13 : ℕ)).factorization 11 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((7 * 13 : ℕ)).factorization 13 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 13 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 13 := (w20_betaA_min13 hβ)
        omega
      · have h1 : ((7 * 13 : ℕ)).factorization 17 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp7 : p ≠ 7 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp13 : p ≠ 13 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((7 * 13 : ℕ)).factorization p = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp7, hp11, hp13, hp17]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (7 * 13 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((7 * 13 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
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
  have hfam2 : (D : ℚ) * (∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (7 * 13 : ℕ)) (X := D) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((7 * 13 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((7 * 13 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((7 * 13 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((7 * 13 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((7 * 13 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) - (D : ℚ) * I D := by
      rw [← hsplit]
      ring
    linarith [h, h4, hσ]
  have hfam1 : (D : ℚ) * (∑ s ∈ ((7 * 13 : ℕ)).divisors, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D / q + 1) : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (7 * 13 : ℕ)) (X := D / q) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((7 * 13 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D / q), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((7 * 13 : ℕ)).divisors, (s : ℚ) *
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
    simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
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
          · show e.factorization 11 ≤ w20Kappa 13 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ)) := by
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
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (5 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ))))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((288 : ℚ) / 187) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0217
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (5 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ))))) =
            (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ))))) := by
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
    · have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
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
          · show e.factorization 11 ≤ w20Kappa 13 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 19 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (19 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (19 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (19 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (19 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (19 * s) ({3} : Finset ℕ))))) ≤ (19 : ℚ) * (Psi M (D / 19 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (19 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((288 : ℚ) / 187) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0219
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (19 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (19 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (19 * s) ({3} : Finset ℕ))))) := by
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
          (Psi (M * 19) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((288 : ℚ) / 187) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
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
          · show e.factorization 11 ≤ w20Kappa 13 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 23 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (23 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (23 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (23 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (23 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (23 * s) ({3} : Finset ℕ))))) ≤ (23 : ℚ) * (Psi M (D / 23 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (23 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((288 : ℚ) / 187) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0221
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (23 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (23 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (23 * s) ({3} : Finset ℕ))))) := by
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
          (Psi (M * 23) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((288 : ℚ) / 187) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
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
          · show e.factorization 11 ≤ w20Kappa 13 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (29 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (29 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (29 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (29 * s) ({3} : Finset ℕ))))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((288 : ℚ) / 187) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0223
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (29 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (29 * s) ({3} : Finset ℕ))))) := by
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
    · have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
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
          · show e.factorization 11 ≤ w20Kappa 13 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 31 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (31 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (31 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (31 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (31 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (31 * s) ({3} : Finset ℕ))))) ≤ (31 : ℚ) * (Psi M (D / 31 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (31 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((288 : ℚ) / 187) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0225
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (31 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (31 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (31 * s) ({3} : Finset ℕ))))) := by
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
          (Psi (M * 31) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((288 : ℚ) / 187) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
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
          · show e.factorization 11 ≤ w20Kappa 13 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 37 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (37 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (37 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (37 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (37 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (37 * s) ({3} : Finset ℕ))))) ≤ (37 : ℚ) * (Psi M (D / 37 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (37 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((288 : ℚ) / 187) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0227
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (37 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (37 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (37 * s) ({3} : Finset ℕ))))) := by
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
          (Psi (M * 37) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((288 : ℚ) / 187) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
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
          · show e.factorization 11 ≤ w20Kappa 13 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 41 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (41 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (41 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (41 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (41 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (41 * s) ({3} : Finset ℕ))))) ≤ (41 : ℚ) * (Psi M (D / 41 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (41 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((288 : ℚ) / 187) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0229
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (41 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (41 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (41 * s) ({3} : Finset ℕ))))) := by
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
          (Psi (M * 41) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((288 : ℚ) / 187) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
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
          · show e.factorization 11 ≤ w20Kappa 13 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 43 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (43 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (43 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (43 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (43 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (43 * s) ({3} : Finset ℕ))))) ≤ (43 : ℚ) * (Psi M (D / 43 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (43 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((288 : ℚ) / 187) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0231
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (43 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (43 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (43 * s) ({3} : Finset ℕ))))) := by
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
          (Psi (M * 43) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((288 : ℚ) / 187) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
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
          · show e.factorization 11 ≤ w20Kappa 13 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 47 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (47 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (47 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (47 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (47 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (47 * s) ({3} : Finset ℕ))))) ≤ (47 : ℚ) * (Psi M (D / 47 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (47 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((288 : ℚ) / 187) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0233
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (47 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (47 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (47 * s) ({3} : Finset ℕ))))) := by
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
          (Psi (M * 47) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((288 : ℚ) / 187) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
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
          · show e.factorization 11 ≤ w20Kappa 13 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 53 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (53 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (53 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (53 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (53 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (53 * s) ({3} : Finset ℕ))))) ≤ (53 : ℚ) * (Psi M (D / 53 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (53 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((288 : ℚ) / 187) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0235
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (53 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (53 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (53 * s) ({3} : Finset ℕ))))) := by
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
          (Psi (M * 53) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((288 : ℚ) / 187) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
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
          · show e.factorization 11 ≤ w20Kappa 13 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 59 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (59 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (59 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (59 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (59 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (59 * s) ({3} : Finset ℕ))))) ≤ (59 : ℚ) * (Psi M (D / 59 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (59 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((288 : ℚ) / 187) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0237
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (59 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (59 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (59 * s) ({3} : Finset ℕ))))) := by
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
          (Psi (M * 59) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((288 : ℚ) / 187) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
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
          · show e.factorization 11 ≤ w20Kappa 13 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 61 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (61 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (61 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (61 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (61 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (61 * s) ({3} : Finset ℕ))))) ≤ (61 : ℚ) * (Psi M (D / 61 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (61 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((288 : ℚ) / 187) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0239
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (61 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (61 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (61 * s) ({3} : Finset ℕ))))) := by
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
          (Psi (M * 61) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((288 : ℚ) / 187) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
    simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)) := by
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
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (5 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((312 : ℚ) / 187) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0218
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) =
            (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) := by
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
    · have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 19 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (19 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (19 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ))))) ≤ (19 : ℚ) * (Psi M (D / 19 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (19 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((312 : ℚ) / 187) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0220
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (19 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (19 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ))))) := by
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
          (Psi (M * 19) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((312 : ℚ) / 187) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 23 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (23 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (23 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ))))) ≤ (23 : ℚ) * (Psi M (D / 23 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (23 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((312 : ℚ) / 187) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0222
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (23 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (23 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ))))) := by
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
          (Psi (M * 23) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((312 : ℚ) / 187) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (29 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((312 : ℚ) / 187) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0224
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) := by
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
    · have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 31 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (31 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (31 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ))))) ≤ (31 : ℚ) * (Psi M (D / 31 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (31 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((312 : ℚ) / 187) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0226
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (31 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (31 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ))))) := by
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
          (Psi (M * 31) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((312 : ℚ) / 187) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 37 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (37 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (37 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ))))) ≤ (37 : ℚ) * (Psi M (D / 37 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (37 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((312 : ℚ) / 187) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0228
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (37 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (37 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ))))) := by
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
          (Psi (M * 37) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((312 : ℚ) / 187) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 41 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (41 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (41 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ))))) ≤ (41 : ℚ) * (Psi M (D / 41 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (41 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((312 : ℚ) / 187) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0230
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (41 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (41 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ))))) := by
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
          (Psi (M * 41) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((312 : ℚ) / 187) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 43 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (43 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (43 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ))))) ≤ (43 : ℚ) * (Psi M (D / 43 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (43 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((312 : ℚ) / 187) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0232
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (43 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (43 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ))))) := by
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
          (Psi (M * 43) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((312 : ℚ) / 187) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 47 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (47 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (47 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ))))) ≤ (47 : ℚ) * (Psi M (D / 47 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (47 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((312 : ℚ) / 187) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0234
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (47 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (47 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ))))) := by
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
          (Psi (M * 47) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((312 : ℚ) / 187) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 53 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (53 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (53 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ))))) ≤ (53 : ℚ) * (Psi M (D / 53 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (53 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((312 : ℚ) / 187) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0236
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (53 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (53 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ))))) := by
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
          (Psi (M * 53) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((312 : ℚ) / 187) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 59 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (59 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (59 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ))))) ≤ (59 : ℚ) * (Psi M (D / 59 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (59 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((312 : ℚ) / 187) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0238
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (59 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (59 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ))))) := by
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
          (Psi (M * 59) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((312 : ℚ) / 187) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 61 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (61 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (61 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ))))) ≤ (61 : ℚ) * (Psi M (D / 61 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (61 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((312 : ℚ) / 187) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0240
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (61 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (61 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ))))) := by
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
          (Psi (M * 61) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((312 : ℚ) / 187) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]




open Finset

set_option maxHeartbeats 6400000 in
theorem w19gapA_nq_15 {M q D : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hqmem : q ∈ w12QsA)
    (hqD : ¬ q ∣ D) (hS : D.primeFactors = ({3, 13, 17} : Finset ℕ)) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDM : D ∣ M := by
    have hcop : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
    exact hcop.dvd_of_dvd_mul_right hDdvdMq
  have hR0val : (7 * 11 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((7 * 11 : ℕ)).primeFactors = ({7, 11} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 7 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 11 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 7, 11, 77} ⊆ ((7 * 11 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (7 * 11 : ℕ) ∣ M / D := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hDM) hD0).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hDM]
    show ((7 * 11 : ℕ)).factorization p ≤ M.factorization p - D.factorization p
    by_cases hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((7 * 11 : ℕ)).factorization 3 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((7 * 11 : ℕ)).factorization 7 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 7 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 7 := (w20_betaA_min7 hβ)
        omega
      · have h1 : ((7 * 11 : ℕ)).factorization 11 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 11 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 11 := (w20_betaA_min11 hβ)
        omega
      · have h1 : ((7 * 11 : ℕ)).factorization 13 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((7 * 11 : ℕ)).factorization 17 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp7 : p ≠ 7 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp13 : p ≠ 13 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((7 * 11 : ℕ)).factorization p = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp7, hp11, hp13, hp17]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (7 * 11 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((7 * 11 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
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
  have hfam2 : (D : ℚ) * (∑ s ∈ ((7 * 11 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (7 * 11 : ℕ)) (X := D) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((7 * 11 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((7 * 11 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((7 * 11 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((7 * 11 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((7 * 11 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((7 * 11 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) - (D : ℚ) * I D := by
      rw [← hsplit]
      ring
    linarith [h, h4, hσ]
  have hfam1 : (D : ℚ) * (∑ s ∈ ((7 * 11 : ℕ)).divisors, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D / q + 1) : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (7 * 11 : ℕ)) (X := D / q) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((7 * 11 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D / q), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((7 * 11 : ℕ)).divisors, (s : ℚ) *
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
    have ht0 : (((336 : ℚ) / 221) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => (if p = 3 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))) (by
        intro p hp
        rw [hS] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 3
          exact hf3
        · show (1 : ℕ) ≤ D.factorization 13
          exact hf13
        · show (1 : ℕ) ≤ D.factorization 17
          exact hf17)
      rw [hS] at hprod
      have heval : (∏ p ∈ ({3, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => (if p = 3 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((336 : ℚ) / 221) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hBle1 : ∀ s ∈ ({7, 11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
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
          · show e.factorization 13 ≤ w20Kappa 11 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ)) := by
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
          · show e.factorization 13 ≤ w20Kappa (5 * 1) ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa (5 * 1) ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (5 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ))))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((336 : ℚ) / 221) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0241
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (5 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ))))) =
            (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((336 : ℝ) / 221) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((336 : ℚ) / 221) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((336 : ℝ) / 221))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((336 : ℝ) / 221)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((336 : ℝ) / 221)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((336 : ℚ) / 221) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7, 11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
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
          · show e.factorization 13 ≤ w20Kappa 11 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 19 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (19 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (19 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (19 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (19 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (19 * s) ({3} : Finset ℕ))))) ≤ (19 : ℚ) * (Psi M (D / 19 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (19 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((336 : ℚ) / 221) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0243
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (19 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (19 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (19 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((336 : ℝ) / 221) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((336 : ℚ) / 221) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((336 : ℝ) / 221))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((336 : ℝ) / 221)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((336 : ℝ) / 221)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((336 : ℚ) / 221) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7, 11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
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
          · show e.factorization 13 ≤ w20Kappa 11 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 23 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (23 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (23 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (23 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (23 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (23 * s) ({3} : Finset ℕ))))) ≤ (23 : ℚ) * (Psi M (D / 23 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (23 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((336 : ℚ) / 221) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0245
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (23 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (23 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (23 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((336 : ℝ) / 221) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((336 : ℚ) / 221) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((336 : ℝ) / 221))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((336 : ℝ) / 221)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((336 : ℝ) / 221)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((336 : ℚ) / 221) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7, 11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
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
          · show e.factorization 13 ≤ w20Kappa 11 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (29 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (29 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (29 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (29 * s) ({3} : Finset ℕ))))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((336 : ℚ) / 221) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0247
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (29 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (29 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((336 : ℝ) / 221) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((336 : ℚ) / 221) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((336 : ℝ) / 221))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((336 : ℝ) / 221)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((336 : ℝ) / 221)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((336 : ℚ) / 221) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7, 11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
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
          · show e.factorization 13 ≤ w20Kappa 11 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 31 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (31 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (31 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (31 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (31 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (31 * s) ({3} : Finset ℕ))))) ≤ (31 : ℚ) * (Psi M (D / 31 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (31 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((336 : ℚ) / 221) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0249
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (31 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (31 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (31 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((336 : ℝ) / 221) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((336 : ℚ) / 221) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((336 : ℝ) / 221))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((336 : ℝ) / 221)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((336 : ℝ) / 221)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((336 : ℚ) / 221) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7, 11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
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
          · show e.factorization 13 ≤ w20Kappa 11 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 37 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (37 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (37 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (37 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (37 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (37 * s) ({3} : Finset ℕ))))) ≤ (37 : ℚ) * (Psi M (D / 37 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (37 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((336 : ℚ) / 221) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0251
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (37 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (37 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (37 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((336 : ℝ) / 221) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((336 : ℚ) / 221) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((336 : ℝ) / 221))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((336 : ℝ) / 221)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((336 : ℝ) / 221)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((336 : ℚ) / 221) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7, 11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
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
          · show e.factorization 13 ≤ w20Kappa 11 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 41 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (41 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (41 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (41 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (41 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (41 * s) ({3} : Finset ℕ))))) ≤ (41 : ℚ) * (Psi M (D / 41 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (41 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((336 : ℚ) / 221) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0253
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (41 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (41 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (41 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((336 : ℝ) / 221) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((336 : ℚ) / 221) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((336 : ℝ) / 221))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((336 : ℝ) / 221)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((336 : ℝ) / 221)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((336 : ℚ) / 221) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7, 11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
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
          · show e.factorization 13 ≤ w20Kappa 11 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 43 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (43 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (43 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (43 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (43 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (43 * s) ({3} : Finset ℕ))))) ≤ (43 : ℚ) * (Psi M (D / 43 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (43 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((336 : ℚ) / 221) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0255
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (43 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (43 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (43 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((336 : ℝ) / 221) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((336 : ℚ) / 221) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((336 : ℝ) / 221))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((336 : ℝ) / 221)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((336 : ℝ) / 221)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((336 : ℚ) / 221) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7, 11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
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
          · show e.factorization 13 ≤ w20Kappa 11 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 47 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (47 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (47 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (47 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (47 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (47 * s) ({3} : Finset ℕ))))) ≤ (47 : ℚ) * (Psi M (D / 47 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (47 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((336 : ℚ) / 221) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0257
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (47 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (47 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (47 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((336 : ℝ) / 221) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((336 : ℚ) / 221) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((336 : ℝ) / 221))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((336 : ℝ) / 221)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((336 : ℝ) / 221)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((336 : ℚ) / 221) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7, 11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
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
          · show e.factorization 13 ≤ w20Kappa 11 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 53 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (53 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (53 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (53 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (53 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (53 * s) ({3} : Finset ℕ))))) ≤ (53 : ℚ) * (Psi M (D / 53 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (53 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((336 : ℚ) / 221) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0259
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (53 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (53 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (53 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((336 : ℝ) / 221) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((336 : ℚ) / 221) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((336 : ℝ) / 221))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((336 : ℝ) / 221)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((336 : ℝ) / 221)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((336 : ℚ) / 221) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7, 11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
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
          · show e.factorization 13 ≤ w20Kappa 11 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 59 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (59 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (59 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (59 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (59 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (59 * s) ({3} : Finset ℕ))))) ≤ (59 : ℚ) * (Psi M (D / 59 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (59 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((336 : ℚ) / 221) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0261
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (59 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (59 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (59 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((336 : ℝ) / 221) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((336 : ℚ) / 221) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((336 : ℝ) / 221))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((336 : ℝ) / 221)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((336 : ℝ) / 221)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((336 : ℚ) / 221) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7, 11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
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
          · show e.factorization 13 ≤ w20Kappa 11 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 61 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (61 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (61 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (61 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (61 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (61 * s) ({3} : Finset ℕ))))) ≤ (61 : ℚ) * (Psi M (D / 61 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (61 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((336 : ℚ) / 221) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0263
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (61 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (61 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 221) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (61 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((336 : ℝ) / 221) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((336 : ℚ) / 221) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((336 : ℝ) / 221))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((336 : ℝ) / 221)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((336 : ℝ) / 221)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((336 : ℚ) / 221) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
  · have hfL3 : 2 ≤ D.factorization 3 := by omega
    have ht0 : (((28 : ℚ) / 17) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => (if p = 3 then 2 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))) (by
        intro p hp
        rw [hS] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · show (2 : ℕ) ≤ D.factorization 3
          exact hfL3
        · show (1 : ℕ) ≤ D.factorization 13
          exact hf13
        · show (1 : ℕ) ≤ D.factorization 17
          exact hf17)
      rw [hS] at hprod
      have heval : (∏ p ∈ ({3, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => (if p = 3 then 2 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((28 : ℚ) / 17) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hBle1 : ∀ s ∈ ({7, 11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)) := by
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
      have hA1 : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (5 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((28 : ℚ) / 17) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0242
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) =
            (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((28 : ℝ) / 17) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((28 : ℚ) / 17) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((28 : ℝ) / 17))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((28 : ℝ) / 17)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((28 : ℝ) / 17)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((28 : ℚ) / 17) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7, 11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 19 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (19 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (19 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ))))) ≤ (19 : ℚ) * (Psi M (D / 19 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (19 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((28 : ℚ) / 17) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0244
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (19 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (19 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((28 : ℝ) / 17) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((28 : ℚ) / 17) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((28 : ℝ) / 17))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((28 : ℝ) / 17)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((28 : ℝ) / 17)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((28 : ℚ) / 17) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7, 11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 23 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (23 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (23 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ))))) ≤ (23 : ℚ) * (Psi M (D / 23 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (23 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((28 : ℚ) / 17) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0246
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (23 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (23 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((28 : ℝ) / 17) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((28 : ℚ) / 17) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((28 : ℝ) / 17))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((28 : ℝ) / 17)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((28 : ℝ) / 17)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((28 : ℚ) / 17) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7, 11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (29 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((28 : ℚ) / 17) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0248
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((28 : ℝ) / 17) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((28 : ℚ) / 17) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((28 : ℝ) / 17))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((28 : ℝ) / 17)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((28 : ℝ) / 17)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((28 : ℚ) / 17) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7, 11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 31 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (31 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (31 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ))))) ≤ (31 : ℚ) * (Psi M (D / 31 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (31 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((28 : ℚ) / 17) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0250
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (31 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (31 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((28 : ℝ) / 17) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((28 : ℚ) / 17) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((28 : ℝ) / 17))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((28 : ℝ) / 17)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((28 : ℝ) / 17)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((28 : ℚ) / 17) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7, 11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 37 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (37 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (37 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ))))) ≤ (37 : ℚ) * (Psi M (D / 37 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (37 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((28 : ℚ) / 17) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0252
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (37 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (37 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((28 : ℝ) / 17) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((28 : ℚ) / 17) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((28 : ℝ) / 17))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((28 : ℝ) / 17)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((28 : ℝ) / 17)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((28 : ℚ) / 17) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7, 11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 41 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (41 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (41 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ))))) ≤ (41 : ℚ) * (Psi M (D / 41 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (41 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((28 : ℚ) / 17) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0254
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (41 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (41 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((28 : ℝ) / 17) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((28 : ℚ) / 17) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((28 : ℝ) / 17))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((28 : ℝ) / 17)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((28 : ℝ) / 17)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((28 : ℚ) / 17) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7, 11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 43 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (43 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (43 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ))))) ≤ (43 : ℚ) * (Psi M (D / 43 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (43 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((28 : ℚ) / 17) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0256
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (43 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (43 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((28 : ℝ) / 17) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((28 : ℚ) / 17) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((28 : ℝ) / 17))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((28 : ℝ) / 17)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((28 : ℝ) / 17)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((28 : ℚ) / 17) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7, 11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 47 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (47 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (47 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ))))) ≤ (47 : ℚ) * (Psi M (D / 47 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (47 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((28 : ℚ) / 17) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0258
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (47 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (47 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((28 : ℝ) / 17) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((28 : ℚ) / 17) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((28 : ℝ) / 17))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((28 : ℝ) / 17)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((28 : ℝ) / 17)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((28 : ℚ) / 17) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7, 11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 53 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (53 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (53 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ))))) ≤ (53 : ℚ) * (Psi M (D / 53 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (53 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((28 : ℚ) / 17) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0260
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (53 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (53 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((28 : ℝ) / 17) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((28 : ℚ) / 17) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((28 : ℝ) / 17))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((28 : ℝ) / 17)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((28 : ℝ) / 17)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((28 : ℚ) / 17) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7, 11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 59 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (59 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (59 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ))))) ≤ (59 : ℚ) * (Psi M (D / 59 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (59 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((28 : ℚ) / 17) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0262
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (59 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (59 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((28 : ℝ) / 17) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((28 : ℚ) / 17) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((28 : ℝ) / 17))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((28 : ℝ) / 17)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((28 : ℝ) / 17)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((28 : ℚ) / 17) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({7, 11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 7 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 61 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (61 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (61 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ))))) ≤ (61 : ℚ) * (Psi M (D / 61 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (61 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((28 : ℚ) / 17) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0264
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (61 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({7, 11} : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (61 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((28 : ℚ) / 17) - w20Fprod ({3, 13, 17} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((28 : ℝ) / 17) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((28 : ℚ) / 17) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((28 : ℝ) / 17))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((28 : ℝ) / 17)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((28 : ℝ) / 17)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((28 : ℚ) / 17) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]

set_option maxHeartbeats 6400000 in
theorem w19gapA_nq_16 {M q D : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hqmem : q ∈ w12QsA)
    (hqD : ¬ q ∣ D) (hS : D.primeFactors = ({7, 11, 13} : Finset ℕ)) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDM : D ∣ M := by
    have hcop : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
    exact hcop.dvd_of_dvd_mul_right hDdvdMq
  have hR0val : (3 * 17 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((3 * 17 : ℕ)).primeFactors = ({3, 17} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 3 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 17 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 3, 17, 51} ⊆ ((3 * 17 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (3 * 17 : ℕ) ∣ M / D := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hDM) hD0).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hDM]
    show ((3 * 17 : ℕ)).factorization p ≤ M.factorization p - D.factorization p
    by_cases hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((3 * 17 : ℕ)).factorization 3 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 3 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 3 := (w20_betaA_min3 hβ)
        omega
      · have h1 : ((3 * 17 : ℕ)).factorization 7 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((3 * 17 : ℕ)).factorization 11 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((3 * 17 : ℕ)).factorization 13 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((3 * 17 : ℕ)).factorization 17 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 17 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 17 := (w20_betaA_min17 hβ)
        omega
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp7 : p ≠ 7 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp13 : p ≠ 13 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((3 * 17 : ℕ)).factorization p = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp7, hp11, hp13, hp17]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (3 * 17 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((3 * 17 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
    rw [hR0pf] at h1
    have h2 : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpD, hDne⟩
    rw [hS] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h | h <;> norm_num at h
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  have hgapQ : (Psi (M * q) (D + 1) : ℚ) = (Psi M (D + 1) : ℚ) + (q : ℚ) * (Psi M (D / q + 1) : ℚ) :=
    w20_Psi_mul_prime hq hqnM hMne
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
  have hf13 : 1 ≤ D.factorization 13 := by
    have hmem : 13 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd13 : 13 ∣ D := by
    have h1 : (13 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf13
    simpa using h1
  have hfam2 : (D : ℚ) * (∑ s ∈ ((3 * 17 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (3 * 17 : ℕ)) (X := D) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((3 * 17 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((3 * 17 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((3 * 17 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((3 * 17 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((3 * 17 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((3 * 17 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) - (D : ℚ) * I D := by
      rw [← hsplit]
      ring
    linarith [h, h4, hσ]
  have hfam1 : (D : ℚ) * (∑ s ∈ ((3 * 17 : ℕ)).divisors, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D / q + 1) : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (3 * 17 : ℕ)) (X := D / q) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((3 * 17 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D / q), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((3 * 17 : ℕ)).divisors, (s : ℚ) *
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
  have ht0 : (((192 : ℚ) / 143) : ℚ) ≤ I D := by
    have hprod := w20_prod_f_le_I hDne (L := (fun p => (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) (by
      intro p hp
      rw [hS] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show (1 : ℕ) ≤ D.factorization 7
        exact hf7
      · show (1 : ℕ) ≤ D.factorization 11
        exact hf11
      · show (1 : ℕ) ≤ D.factorization 13
        exact hf13)
    rw [hS] at hprod
    have heval : (∏ p ∈ ({7, 11, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
        ((192 : ℚ) / 143) := by
      norm_num [Finset.prod_insert, Finset.sum_range_succ]
    exact le_trans (le_of_eq heval.symm) hprod
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hBle1 : ∀ s ∈ ({3, 17, 51} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 3 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 3 (∅ : Finset ℕ) 13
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
        · show e.factorization 7 ≤ w20Kappa 17 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 17 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact hG3
      · have hG3 := w20_sum_inv_le (D := D) (c := 51) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 51 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 51 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 51 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact hG3
    have hBle2 : ∀ s ∈ ({1, 3} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (5 * s) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact hG3
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (5 * 3) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa (5 * 3) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (5 * 3) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact hG3
    have hA1 : (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) ≤
        ∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (5 * s))) ≤
        ∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (5 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (5 * s)))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 143) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0265
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) + (5 : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (5 * s)))) =
          (D : ℚ) * (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (5 * s)))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((192 : ℝ) / 143) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((192 : ℚ) / 143) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 143))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((192 : ℝ) / 143)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 143)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 143) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 17, 51} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 3 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 3 (∅ : Finset ℕ) 13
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
        · show e.factorization 7 ≤ w20Kappa 17 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 17 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact hG3
      · have hG3 := w20_sum_inv_le (D := D) (c := 51) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 51 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 51 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 51 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact hG3
    have hBle2 : ∀ s ∈ ({1, 3} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 19 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (19 * s) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 19 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (19 * 1) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa (19 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (19 * 1) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact hG3
      · have hG3 := w20_sum_inv_le (D := D) (c := 19 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (19 * 3) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa (19 * 3) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (19 * 3) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact hG3
    have hA1 : (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) ≤
        ∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (19 * s))) ≤
        ∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (19 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (19 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (19 * s)))) ≤ (19 : ℚ) * (Psi M (D / 19 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (19 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 143) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0266
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) + (19 : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (19 * s)))) =
          (D : ℚ) * (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) + (19 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (19 * s)))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((192 : ℝ) / 143) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((192 : ℚ) / 143) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 143))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((192 : ℝ) / 143)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 143)) + 1 / 1000) ≤
        (Psi (M * 19) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 143) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 17, 51} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 3 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 3 (∅ : Finset ℕ) 13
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
        · show e.factorization 7 ≤ w20Kappa 17 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 17 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact hG3
      · have hG3 := w20_sum_inv_le (D := D) (c := 51) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 51 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 51 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 51 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact hG3
    have hBle2 : ∀ s ∈ ({1, 3} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 23 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (23 * s) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 23 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (23 * 1) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa (23 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (23 * 1) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact hG3
      · have hG3 := w20_sum_inv_le (D := D) (c := 23 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (23 * 3) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa (23 * 3) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (23 * 3) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact hG3
    have hA1 : (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) ≤
        ∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (23 * s))) ≤
        ∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (23 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (23 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (23 * s)))) ≤ (23 : ℚ) * (Psi M (D / 23 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (23 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 143) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0267
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) + (23 : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (23 * s)))) =
          (D : ℚ) * (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) + (23 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (23 * s)))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((192 : ℝ) / 143) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((192 : ℚ) / 143) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 143))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((192 : ℝ) / 143)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 143)) + 1 / 1000) ≤
        (Psi (M * 23) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 143) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 17, 51} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 3 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 3 (∅ : Finset ℕ) 13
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
        · show e.factorization 7 ≤ w20Kappa 17 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 17 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact hG3
      · have hG3 := w20_sum_inv_le (D := D) (c := 51) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 51 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 51 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 51 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact hG3
    have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (29 * s) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (29 * 1) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa (29 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (29 * 1) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact hG3
    have hA1 : (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) ≤
        ∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (29 * s))) ≤
        ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (29 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (29 * s)))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 143) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0268
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) + (29 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (29 * s)))) =
          (D : ℚ) * (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (29 * s)))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((192 : ℝ) / 143) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((192 : ℚ) / 143) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 143))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((192 : ℝ) / 143)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 143)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 143) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 17, 51} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 3 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 3 (∅ : Finset ℕ) 13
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
        · show e.factorization 7 ≤ w20Kappa 17 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 17 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact hG3
      · have hG3 := w20_sum_inv_le (D := D) (c := 51) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 51 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 51 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 51 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact hG3
    have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 31 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (31 * s) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 31 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (31 * 1) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa (31 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (31 * 1) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact hG3
    have hA1 : (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) ≤
        ∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (31 * s))) ≤
        ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (31 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (31 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (31 * s)))) ≤ (31 : ℚ) * (Psi M (D / 31 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (31 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 143) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0269
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) + (31 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (31 * s)))) =
          (D : ℚ) * (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) + (31 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (31 * s)))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((192 : ℝ) / 143) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((192 : ℚ) / 143) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 143))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((192 : ℝ) / 143)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 143)) + 1 / 1000) ≤
        (Psi (M * 31) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 143) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 17, 51} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 3 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 3 (∅ : Finset ℕ) 13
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
        · show e.factorization 7 ≤ w20Kappa 17 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 17 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact hG3
      · have hG3 := w20_sum_inv_le (D := D) (c := 51) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 51 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 51 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 51 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact hG3
    have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 37 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (37 * s) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 37 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (37 * 1) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa (37 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (37 * 1) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact hG3
    have hA1 : (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) ≤
        ∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (37 * s))) ≤
        ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (37 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (37 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (37 * s)))) ≤ (37 : ℚ) * (Psi M (D / 37 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (37 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 143) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0270
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) + (37 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (37 * s)))) =
          (D : ℚ) * (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) + (37 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (37 * s)))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((192 : ℝ) / 143) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((192 : ℚ) / 143) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 143))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((192 : ℝ) / 143)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 143)) + 1 / 1000) ≤
        (Psi (M * 37) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 143) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 17, 51} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 3 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 3 (∅ : Finset ℕ) 13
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
        · show e.factorization 7 ≤ w20Kappa 17 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 17 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact hG3
      · have hG3 := w20_sum_inv_le (D := D) (c := 51) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 51 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 51 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 51 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact hG3
    have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 41 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (41 * s) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 41 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (41 * 1) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa (41 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (41 * 1) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact hG3
    have hA1 : (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) ≤
        ∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (41 * s))) ≤
        ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (41 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (41 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (41 * s)))) ≤ (41 : ℚ) * (Psi M (D / 41 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (41 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 143) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0271
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) + (41 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (41 * s)))) =
          (D : ℚ) * (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) + (41 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (41 * s)))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((192 : ℝ) / 143) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((192 : ℚ) / 143) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 143))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((192 : ℝ) / 143)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 143)) + 1 / 1000) ≤
        (Psi (M * 41) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 143) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 17, 51} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 3 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 3 (∅ : Finset ℕ) 13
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
        · show e.factorization 7 ≤ w20Kappa 17 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 17 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact hG3
      · have hG3 := w20_sum_inv_le (D := D) (c := 51) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 51 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 51 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 51 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact hG3
    have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 43 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (43 * s) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 43 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (43 * 1) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa (43 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (43 * 1) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact hG3
    have hA1 : (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) ≤
        ∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (43 * s))) ≤
        ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (43 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (43 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (43 * s)))) ≤ (43 : ℚ) * (Psi M (D / 43 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (43 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 143) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0272
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) + (43 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (43 * s)))) =
          (D : ℚ) * (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) + (43 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (43 * s)))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((192 : ℝ) / 143) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((192 : ℚ) / 143) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 143))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((192 : ℝ) / 143)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 143)) + 1 / 1000) ≤
        (Psi (M * 43) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 143) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 17, 51} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 3 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 3 (∅ : Finset ℕ) 13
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
        · show e.factorization 7 ≤ w20Kappa 17 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 17 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact hG3
      · have hG3 := w20_sum_inv_le (D := D) (c := 51) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 51 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 51 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 51 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact hG3
    have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 47 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (47 * s) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 47 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (47 * 1) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa (47 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (47 * 1) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact hG3
    have hA1 : (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) ≤
        ∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (47 * s))) ≤
        ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (47 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (47 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (47 * s)))) ≤ (47 : ℚ) * (Psi M (D / 47 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (47 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 143) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0273
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) + (47 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (47 * s)))) =
          (D : ℚ) * (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) + (47 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (47 * s)))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((192 : ℝ) / 143) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((192 : ℚ) / 143) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 143))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((192 : ℝ) / 143)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 143)) + 1 / 1000) ≤
        (Psi (M * 47) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 143) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 17, 51} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 3 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 3 (∅ : Finset ℕ) 13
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
        · show e.factorization 7 ≤ w20Kappa 17 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 17 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact hG3
      · have hG3 := w20_sum_inv_le (D := D) (c := 51) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 51 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 51 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 51 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact hG3
    have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 53 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (53 * s) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 53 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (53 * 1) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa (53 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (53 * 1) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact hG3
    have hA1 : (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) ≤
        ∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (53 * s))) ≤
        ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (53 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (53 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (53 * s)))) ≤ (53 : ℚ) * (Psi M (D / 53 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (53 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 143) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0274
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) + (53 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (53 * s)))) =
          (D : ℚ) * (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) + (53 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (53 * s)))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((192 : ℝ) / 143) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((192 : ℚ) / 143) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 143))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((192 : ℝ) / 143)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 143)) + 1 / 1000) ≤
        (Psi (M * 53) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 143) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 17, 51} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 3 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 3 (∅ : Finset ℕ) 13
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
        · show e.factorization 7 ≤ w20Kappa 17 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 17 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact hG3
      · have hG3 := w20_sum_inv_le (D := D) (c := 51) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 51 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 51 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 51 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact hG3
    have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 59 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (59 * s) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 59 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (59 * 1) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa (59 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (59 * 1) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact hG3
    have hA1 : (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) ≤
        ∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (59 * s))) ≤
        ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (59 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (59 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (59 * s)))) ≤ (59 : ℚ) * (Psi M (D / 59 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (59 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 143) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0275
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) + (59 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (59 * s)))) =
          (D : ℚ) * (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) + (59 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (59 * s)))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((192 : ℝ) / 143) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((192 : ℚ) / 143) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 143))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((192 : ℝ) / 143)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 143)) + 1 / 1000) ≤
        (Psi (M * 59) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 143) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 17, 51} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 3 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 3 (∅ : Finset ℕ) 13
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
        · show e.factorization 7 ≤ w20Kappa 17 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 17 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact hG3
      · have hG3 := w20_sum_inv_le (D := D) (c := 51) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 51 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 51 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 51 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact hG3
    have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 61 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (61 * s) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 61 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (61 * 1) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa (61 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (61 * 1) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact hG3
    have hA1 : (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) ≤
        ∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (61 * s))) ≤
        ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (61 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (61 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (61 * s)))) ≤ (61 : ℚ) * (Psi M (D / 61 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (61 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 143) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0276
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) + (61 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (61 * s)))) =
          (D : ℚ) * (∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) s)) + (61 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((192 : ℚ) / 143) - w20Bval ({7, 11, 13} : Finset ℕ) (∅ : Finset ℕ) (61 * s)))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((192 : ℝ) / 143) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((192 : ℚ) / 143) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 143))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((192 : ℝ) / 143)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((192 : ℝ) / 143)) + 1 / 1000) ≤
        (Psi (M * 61) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((192 : ℚ) / 143) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]

set_option maxHeartbeats 6400000 in
theorem w19gapA_nq_17 {M q D : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hqmem : q ∈ w12QsA)
    (hqD : ¬ q ∣ D) (hS : D.primeFactors = ({7, 11, 17} : Finset ℕ)) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDM : D ∣ M := by
    have hcop : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
    exact hcop.dvd_of_dvd_mul_right hDdvdMq
  have hR0val : (3 * 13 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((3 * 13 : ℕ)).primeFactors = ({3, 13} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 3 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 13 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 3, 13, 39} ⊆ ((3 * 13 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (3 * 13 : ℕ) ∣ M / D := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hDM) hD0).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hDM]
    show ((3 * 13 : ℕ)).factorization p ≤ M.factorization p - D.factorization p
    by_cases hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((3 * 13 : ℕ)).factorization 3 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 3 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 3 := (w20_betaA_min3 hβ)
        omega
      · have h1 : ((3 * 13 : ℕ)).factorization 7 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((3 * 13 : ℕ)).factorization 11 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((3 * 13 : ℕ)).factorization 13 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 13 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 13 := (w20_betaA_min13 hβ)
        omega
      · have h1 : ((3 * 13 : ℕ)).factorization 17 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp7 : p ≠ 7 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp13 : p ≠ 13 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((3 * 13 : ℕ)).factorization p = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp7, hp11, hp13, hp17]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (3 * 13 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((3 * 13 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
    rw [hR0pf] at h1
    have h2 : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpD, hDne⟩
    rw [hS] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h | h <;> norm_num at h
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  have hgapQ : (Psi (M * q) (D + 1) : ℚ) = (Psi M (D + 1) : ℚ) + (q : ℚ) * (Psi M (D / q + 1) : ℚ) :=
    w20_Psi_mul_prime hq hqnM hMne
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
  have hf17 : 1 ≤ D.factorization 17 := by
    have hmem : 17 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd17 : 17 ∣ D := by
    have h1 : (17 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf17
    simpa using h1
  have hfam2 : (D : ℚ) * (∑ s ∈ ((3 * 13 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (3 * 13 : ℕ)) (X := D) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((3 * 13 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((3 * 13 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((3 * 13 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((3 * 13 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((3 * 13 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((3 * 13 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) - (D : ℚ) * I D := by
      rw [← hsplit]
      ring
    linarith [h, h4, hσ]
  have hfam1 : (D : ℚ) * (∑ s ∈ ((3 * 13 : ℕ)).divisors, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D / q + 1) : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (3 * 13 : ℕ)) (X := D / q) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((3 * 13 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D / q), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((3 * 13 : ℕ)).divisors, (s : ℚ) *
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
  have ht0 : (((1728 : ℚ) / 1309) : ℚ) ≤ I D := by
    have hprod := w20_prod_f_le_I hDne (L := (fun p => (if p = 7 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) (by
      intro p hp
      rw [hS] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show (1 : ℕ) ≤ D.factorization 7
        exact hf7
      · show (1 : ℕ) ≤ D.factorization 11
        exact hf11
      · show (1 : ℕ) ≤ D.factorization 17
        exact hf17)
    rw [hS] at hprod
    have heval : (∏ p ∈ ({7, 11, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => (if p = 7 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
        ((1728 : ℚ) / 1309) := by
      norm_num [Finset.prod_insert, Finset.sum_range_succ]
    exact le_trans (le_of_eq heval.symm) hprod
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hBle1 : ∀ s ∈ ({3, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 13 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
    have hBle2 : ∀ s ∈ ({1, 3} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 7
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
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (5 * 3) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
    have hA1 : (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (5 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1728 : ℚ) / 1309) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0277
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((1728 : ℝ) / 1309) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((1728 : ℚ) / 1309) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1728 : ℝ) / 1309))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((1728 : ℝ) / 1309)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1728 : ℝ) / 1309)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1728 : ℚ) / 1309) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 13 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
    have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 19 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
    
    have hA1 : (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (19 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (19 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ))))) ≤ (19 : ℚ) * (Psi M (D / 19 + 1) : ℚ) := by
      have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (19 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1728 : ℚ) / 1309) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0278
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (19 : ℚ) * (0 : ℚ)) =
          (D : ℚ) * (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (19 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((1728 : ℝ) / 1309) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((1728 : ℚ) / 1309) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1728 : ℝ) / 1309))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((1728 : ℝ) / 1309)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1728 : ℝ) / 1309)) + 1 / 1000) ≤
        (Psi (M * 19) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1728 : ℚ) / 1309) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 13 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
    have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 23 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
    
    have hA1 : (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (23 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (23 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ))))) ≤ (23 : ℚ) * (Psi M (D / 23 + 1) : ℚ) := by
      have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (23 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1728 : ℚ) / 1309) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0279
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (23 : ℚ) * (0 : ℚ)) =
          (D : ℚ) * (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (23 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((1728 : ℝ) / 1309) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((1728 : ℚ) / 1309) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1728 : ℝ) / 1309))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((1728 : ℝ) / 1309)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1728 : ℝ) / 1309)) + 1 / 1000) ≤
        (Psi (M * 23) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1728 : ℚ) / 1309) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 13 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
    have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
    
    have hA1 : (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (29 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
      have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1728 : ℚ) / 1309) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0280
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * (0 : ℚ)) =
          (D : ℚ) * (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((1728 : ℝ) / 1309) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((1728 : ℚ) / 1309) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1728 : ℝ) / 1309))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((1728 : ℝ) / 1309)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1728 : ℝ) / 1309)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1728 : ℚ) / 1309) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 13 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
    have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 31 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
    
    have hA1 : (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (31 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (31 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ))))) ≤ (31 : ℚ) * (Psi M (D / 31 + 1) : ℚ) := by
      have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (31 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1728 : ℚ) / 1309) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0281
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (31 : ℚ) * (0 : ℚ)) =
          (D : ℚ) * (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (31 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((1728 : ℝ) / 1309) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((1728 : ℚ) / 1309) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1728 : ℝ) / 1309))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((1728 : ℝ) / 1309)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1728 : ℝ) / 1309)) + 1 / 1000) ≤
        (Psi (M * 31) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1728 : ℚ) / 1309) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 13 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
    have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 37 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
    
    have hA1 : (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (37 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (37 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ))))) ≤ (37 : ℚ) * (Psi M (D / 37 + 1) : ℚ) := by
      have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (37 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1728 : ℚ) / 1309) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0282
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (37 : ℚ) * (0 : ℚ)) =
          (D : ℚ) * (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (37 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((1728 : ℝ) / 1309) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((1728 : ℚ) / 1309) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1728 : ℝ) / 1309))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((1728 : ℝ) / 1309)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1728 : ℝ) / 1309)) + 1 / 1000) ≤
        (Psi (M * 37) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1728 : ℚ) / 1309) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 13 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
    have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 41 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
    
    have hA1 : (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (41 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (41 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ))))) ≤ (41 : ℚ) * (Psi M (D / 41 + 1) : ℚ) := by
      have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (41 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1728 : ℚ) / 1309) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0283
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (41 : ℚ) * (0 : ℚ)) =
          (D : ℚ) * (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (41 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((1728 : ℝ) / 1309) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((1728 : ℚ) / 1309) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1728 : ℝ) / 1309))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((1728 : ℝ) / 1309)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1728 : ℝ) / 1309)) + 1 / 1000) ≤
        (Psi (M * 41) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1728 : ℚ) / 1309) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 13 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
    have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 43 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
    
    have hA1 : (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (43 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (43 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ))))) ≤ (43 : ℚ) * (Psi M (D / 43 + 1) : ℚ) := by
      have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (43 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1728 : ℚ) / 1309) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0284
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (43 : ℚ) * (0 : ℚ)) =
          (D : ℚ) * (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (43 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((1728 : ℝ) / 1309) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((1728 : ℚ) / 1309) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1728 : ℝ) / 1309))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((1728 : ℝ) / 1309)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1728 : ℝ) / 1309)) + 1 / 1000) ≤
        (Psi (M * 43) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1728 : ℚ) / 1309) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 13 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
    have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 47 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
    
    have hA1 : (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (47 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (47 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ))))) ≤ (47 : ℚ) * (Psi M (D / 47 + 1) : ℚ) := by
      have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (47 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1728 : ℚ) / 1309) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0285
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (47 : ℚ) * (0 : ℚ)) =
          (D : ℚ) * (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (47 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((1728 : ℝ) / 1309) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((1728 : ℚ) / 1309) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1728 : ℝ) / 1309))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((1728 : ℝ) / 1309)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1728 : ℝ) / 1309)) + 1 / 1000) ≤
        (Psi (M * 47) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1728 : ℚ) / 1309) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 13 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
    have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 53 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
    
    have hA1 : (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (53 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (53 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ))))) ≤ (53 : ℚ) * (Psi M (D / 53 + 1) : ℚ) := by
      have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (53 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1728 : ℚ) / 1309) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0286
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (53 : ℚ) * (0 : ℚ)) =
          (D : ℚ) * (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (53 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((1728 : ℝ) / 1309) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((1728 : ℚ) / 1309) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1728 : ℝ) / 1309))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((1728 : ℝ) / 1309)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1728 : ℝ) / 1309)) + 1 / 1000) ≤
        (Psi (M * 53) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1728 : ℚ) / 1309) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 13 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
    have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 59 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
    
    have hA1 : (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (59 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (59 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ))))) ≤ (59 : ℚ) * (Psi M (D / 59 + 1) : ℚ) := by
      have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (59 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1728 : ℚ) / 1309) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0287
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (59 : ℚ) * (0 : ℚ)) =
          (D : ℚ) * (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (59 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((1728 : ℝ) / 1309) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((1728 : ℚ) / 1309) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1728 : ℝ) / 1309))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((1728 : ℝ) / 1309)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1728 : ℝ) / 1309)) + 1 / 1000) ≤
        (Psi (M * 59) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1728 : ℚ) / 1309) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
      · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 13 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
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
    have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 61 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
    
    have hA1 : (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (61 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (61 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ))))) ≤ (61 : ℚ) * (Psi M (D / 61 + 1) : ℚ) := by
      have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (61 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1728 : ℚ) / 1309) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0288
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (61 : ℚ) * (0 : ℚ)) =
          (D : ℚ) * (∑ s ∈ ({3, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (61 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 1309) - w20Fprod ({7, 11, 17} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((1728 : ℝ) / 1309) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((1728 : ℚ) / 1309) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1728 : ℝ) / 1309))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((1728 : ℝ) / 1309)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1728 : ℝ) / 1309)) + 1 / 1000) ≤
        (Psi (M * 61) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1728 : ℚ) / 1309) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]

end Erdos470
