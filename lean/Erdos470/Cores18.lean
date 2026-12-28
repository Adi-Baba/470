import Erdos470.StepCost53h0
import Erdos470.StepCost53h5
import Mathlib.Tactic

namespace Erdos470





open Finset

set_option maxHeartbeats 6400000 in
theorem w19gapB_qd_20 {M q D D' : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaB M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({3, 19, 23} : Finset ℕ)) (hqmem : q ∈ w12QsB) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hD'0 : D' ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hDeq
    exact hDne hDeq
  have hD'pos : 0 < D' := Nat.pos_of_ne_zero hD'0
  have hD'dvdM : D' ∣ M := by
    have h1 : q * D' ∣ q * M := by
      have htmp := hDdvdMq
      rw [hDeq, mul_comm M q] at htmp
      exact htmp
    exact Nat.dvd_of_mul_dvd_mul_left hq.pos h1
  have hqD' : ¬ q ∣ D' := fun h => hqnM (dvd_trans h hD'dvdM)
  have hdvdD2D : D' ∣ D := ⟨q, by rw [hDeq]; ring⟩
  have hdvdq : q ∣ D := ⟨D', hDeq⟩
  have hsuppD : D.primeFactors = insert q ({3, 19, 23} : Finset ℕ) := by
    rw [w20_suppD_qd hq hDeq hD'0 hDne, hS']
  have hbq : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ p : ℕ, p ≠ q → D.factorization p = D'.factorization p := by
    intro p hpq
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hpq h.symm), zero_add]
  have hqPV : q ∉ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsB] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hsubD' : D'.primeFactors ⊆ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    have h := Nat.primeFactors_mono hD'dvdM hMne
    rwa [w20_betaB_supp hβ hpmax hModd hM0] at h
  have hR0val : (11 * 17 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((11 * 17 : ℕ)).primeFactors = ({11, 17} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 11 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 17 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 11, 17, 187} ⊆ ((11 * 17 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (11 * 17 : ℕ) ∣ M / D' := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hD'dvdM) (Nat.pos_of_ne_zero hD'0)).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hD'dvdM]
    show ((11 * 17 : ℕ)).factorization p ≤ M.factorization p - D'.factorization p
    by_cases hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((11 * 17 : ℕ)).factorization 3 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((11 * 17 : ℕ)).factorization 11 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 11 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
        have h3 : 1 ≤ M.factorization 11 := (w20_betaB_min11 hβ)
        omega
      · have h1 : ((11 * 17 : ℕ)).factorization 17 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 17 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
        have h3 : 1 ≤ M.factorization 17 := (w20_betaB_min17 hβ)
        omega
      · have h1 : ((11 * 17 : ℕ)).factorization 19 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((11 * 17 : ℕ)).factorization 23 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have hp19 : p ≠ 19 := by intro h; subst h; exact hpPV (by decide)
      have hp23 : p ≠ 23 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((11 * 17 : ℕ)).factorization p = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp11, hp17, hp19, hp23]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (11 * 17 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((11 * 17 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
    rw [hR0pf] at h1
    have h2 : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpD, hDne⟩
    rw [hsuppD] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h | h | h <;> first | (subst h; simp at hqPV) | norm_num at h
  have hR0dvdMq : (11 * 17 : ℕ) ∣ (M * q) / D := by
    have hdiv : (M * q) / D = M / D' := by
      rw [hDeq, mul_comm M q, Nat.mul_div_mul_left _ _ hq.pos]
    rw [hdiv]
    exact hR0dvd
  have hf3 : 1 ≤ D'.factorization 3 := by
    have hmem : 3 ∈ D'.primeFactors := by rw [hS']; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd3 : 3 ∣ D' := by
    have h1 : (3 : ℕ) ^ 1 ∣ D' := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hD'0).mpr hf3
    simpa using h1
  have hdvdD3 : 3 ∣ D := dvd_trans hdvd3 hdvdD2D
  have hf19 : 1 ≤ D'.factorization 19 := by
    have hmem : 19 ∈ D'.primeFactors := by rw [hS']; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd19 : 19 ∣ D' := by
    have h1 : (19 : ℕ) ^ 1 ∣ D' := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hD'0).mpr hf19
    simpa using h1
  have hdvdD19 : 19 ∣ D := dvd_trans hdvd19 hdvdD2D
  have hf23 : 1 ≤ D'.factorization 23 := by
    have hmem : 23 ∈ D'.primeFactors := by rw [hS']; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd23 : 23 ∣ D' := by
    have h1 : (23 : ℕ) ^ 1 ∣ D' := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hD'0).mpr hf23
    simpa using h1
  have hdvdD23 : 23 ∣ D := dvd_trans hdvd23 hdvdD2D
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  have hpart : ∀ c : ℕ, (∑ e ∈ D.divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
      (∑ e ∈ D.divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) = I D :=
    fun c => w20_sum_inv_split hD0 c
  have hfamQD : (D : ℚ) * (∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi (M * q) (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := (M * q)) (D := D) (R0 := (11 * 17 : ℕ)) (X := D) (mul_ne_zero hMne hq.ne_zero) hDne hDdvdMq hR0dvdMq (by norm_num) hdisj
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
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl
  · by_cases hb3 : D.factorization 3 ≤ 1
    · have hb3eq' : D'.factorization 3 = 1 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have hb3eqD : D.factorization 3 = 1 := by
        rw [hexpD 3 (haqD 3 (by decide))]
        exact hb3eq'
      have htD : (((768 : ℚ) / 437) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 5 then 1 else (if p = 3 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 5
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 19
            rw [hexpD 19 (haqD 19 (by decide))]
            exact hf19
          · show (1 : ℕ) ≤ D.factorization 23
            rw [hexpD 23 (haqD 23 (by decide))]
            exact hf23)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 5 ({3, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 5 then 1 else (if p = 3 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((768 : ℚ) / 437) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 5 ({3, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3, 5} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 5 ≤ w20Kappa 11 ({3, 5} : Finset ℕ) 5
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 5 ≤ D.factorization 5 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 5
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({3, 5} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 11 ({3, 5} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 11 ({3, 5} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3, 5} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 5 ≤ w20Kappa 17 ({3, 5} : Finset ℕ) 5
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 5 ≤ D.factorization 5 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 5
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({3, 5} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 17 ({3, 5} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 17 ({3, 5} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((768 : ℚ) / 437) - w20Fprod (insert 5 ({3, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((768 : ℚ) / 437) - w20Fprod (insert 5 ({3, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)))) ≤ (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((768 : ℚ) / 437) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bqd_0080
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((768 : ℝ) / 437) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((768 : ℚ) / 437) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((768 : ℝ) / 437))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((768 : ℝ) / 437)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((768 : ℝ) / 437)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((768 : ℚ) / 437) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((832 : ℚ) / 437) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 5 then 1 else (if p = 3 then 2 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 5
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 19
            rw [hexpD 19 (haqD 19 (by decide))]
            exact hf19
          · show (1 : ℕ) ≤ D.factorization 23
            rw [hexpD 23 (haqD 23 (by decide))]
            exact hf23)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 5 ({3, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 5 then 1 else (if p = 3 then 2 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((832 : ℚ) / 437) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 5 ({3, 19, 23} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({5} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 5 ≤ w20Kappa 11 ({5} : Finset ℕ) 5
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 5 ≤ D.factorization 5 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 5
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({5} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 11 ({5} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 11 ({5} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({5} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 5 ≤ w20Kappa 17 ({5} : Finset ℕ) 5
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 5 ≤ D.factorization 5 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 5
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({5} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 17 ({5} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 17 ({5} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((832 : ℚ) / 437) - w20Fprod (insert 5 ({3, 19, 23} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((832 : ℚ) / 437) - w20Fprod (insert 5 ({3, 19, 23} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)))) ≤ (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((832 : ℚ) / 437) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bqd_0081
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((832 : ℝ) / 437) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((832 : ℚ) / 437) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((832 : ℝ) / 437))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((832 : ℝ) / 437)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((832 : ℝ) / 437)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((832 : ℚ) / 437) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
  · by_cases hb3 : D.factorization 3 ≤ 1
    · have hb3eq' : D'.factorization 3 = 1 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have hb3eqD : D.factorization 3 = 1 := by
        rw [hexpD 3 (haqD 3 (by decide))]
        exact hb3eq'
      have htD : (((5120 : ℚ) / 3059) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 7 then 1 else (if p = 3 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 7
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 19
            rw [hexpD 19 (haqD 19 (by decide))]
            exact hf19
          · show (1 : ℕ) ≤ D.factorization 23
            rw [hexpD 23 (haqD 23 (by decide))]
            exact hf23)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 7 ({3, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 7 then 1 else (if p = 3 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((5120 : ℚ) / 3059) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 7 ({3, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 7} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3, 7} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 7 ≤ w20Kappa 11 ({3, 7} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 7 ≤ D.factorization 7 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 7
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({3, 7} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 11 ({3, 7} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 11 ({3, 7} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3, 7} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 7 ≤ w20Kappa 17 ({3, 7} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 7 ≤ D.factorization 7 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 7
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({3, 7} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 17 ({3, 7} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 17 ({3, 7} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((5120 : ℚ) / 3059) - w20Fprod (insert 7 ({3, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 7} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((5120 : ℚ) / 3059) - w20Fprod (insert 7 ({3, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 7} : Finset ℕ)))) ≤ (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((5120 : ℚ) / 3059) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bqd_0082
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((5120 : ℝ) / 3059) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((5120 : ℚ) / 3059) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((5120 : ℝ) / 3059))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((5120 : ℝ) / 3059)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((5120 : ℝ) / 3059)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((5120 : ℚ) / 3059) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((16640 : ℚ) / 9177) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 7 then 1 else (if p = 3 then 2 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 7
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 19
            rw [hexpD 19 (haqD 19 (by decide))]
            exact hf19
          · show (1 : ℕ) ≤ D.factorization 23
            rw [hexpD 23 (haqD 23 (by decide))]
            exact hf23)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 7 ({3, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 7 then 1 else (if p = 3 then 2 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((16640 : ℚ) / 9177) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 7 ({3, 19, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({7} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 7 ≤ w20Kappa 11 ({7} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 7 ≤ D.factorization 7 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 7
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({7} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 11 ({7} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 11 ({7} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({7} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 7 ≤ w20Kappa 17 ({7} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 7 ≤ D.factorization 7 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 7
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({7} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 17 ({7} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 17 ({7} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((16640 : ℚ) / 9177) - w20Fprod (insert 7 ({3, 19, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((16640 : ℚ) / 9177) - w20Fprod (insert 7 ({3, 19, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)))) ≤ (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((16640 : ℚ) / 9177) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bqd_0083
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((16640 : ℝ) / 9177) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((16640 : ℚ) / 9177) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((16640 : ℝ) / 9177))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((16640 : ℝ) / 9177)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((16640 : ℝ) / 9177)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((16640 : ℚ) / 9177) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
  · by_cases hb3 : D.factorization 3 ≤ 1
    · have hb3eq' : D'.factorization 3 = 1 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have hb3eqD : D.factorization 3 = 1 := by
        rw [hexpD 3 (haqD 3 (by decide))]
        exact hb3eq'
      have htD : (((8960 : ℚ) / 5681) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 13 then 1 else (if p = 3 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 13
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 19
            rw [hexpD 19 (haqD 19 (by decide))]
            exact hf19
          · show (1 : ℕ) ≤ D.factorization 23
            rw [hexpD 23 (haqD 23 (by decide))]
            exact hf23)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 13 ({3, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 13 then 1 else (if p = 3 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((8960 : ℚ) / 5681) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 13 ({3, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 13} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3, 13} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 13 ≤ w20Kappa 11 ({3, 13} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 13 ≤ D.factorization 13 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 13
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({3, 13} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 11 ({3, 13} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 11 ({3, 13} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3, 13} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 13 ≤ w20Kappa 17 ({3, 13} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 13 ≤ D.factorization 13 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 13
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({3, 13} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 17 ({3, 13} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 17 ({3, 13} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((8960 : ℚ) / 5681) - w20Fprod (insert 13 ({3, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 13} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((8960 : ℚ) / 5681) - w20Fprod (insert 13 ({3, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 13} : Finset ℕ)))) ≤ (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((8960 : ℚ) / 5681) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bqd_0084
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((8960 : ℝ) / 5681) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((8960 : ℚ) / 5681) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((8960 : ℝ) / 5681))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((8960 : ℝ) / 5681)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((8960 : ℝ) / 5681)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((8960 : ℚ) / 5681) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((2240 : ℚ) / 1311) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 13 then 1 else (if p = 3 then 2 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 13
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 19
            rw [hexpD 19 (haqD 19 (by decide))]
            exact hf19
          · show (1 : ℕ) ≤ D.factorization 23
            rw [hexpD 23 (haqD 23 (by decide))]
            exact hf23)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 13 ({3, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 13 then 1 else (if p = 3 then 2 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((2240 : ℚ) / 1311) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 13 ({3, 19, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({13} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 13 ≤ w20Kappa 11 ({13} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 13 ≤ D.factorization 13 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 13
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({13} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 11 ({13} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 11 ({13} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({13} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 13 ≤ w20Kappa 17 ({13} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 13 ≤ D.factorization 13 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 13
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({13} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 17 ({13} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 17 ({13} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((2240 : ℚ) / 1311) - w20Fprod (insert 13 ({3, 19, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((2240 : ℚ) / 1311) - w20Fprod (insert 13 ({3, 19, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)))) ≤ (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((2240 : ℚ) / 1311) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bqd_0085
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((2240 : ℝ) / 1311) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((2240 : ℚ) / 1311) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((2240 : ℝ) / 1311))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((2240 : ℝ) / 1311)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((2240 : ℝ) / 1311)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((2240 : ℚ) / 1311) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
  · by_cases hb3 : D.factorization 3 ≤ 1
    · have hb3eq' : D'.factorization 3 = 1 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have hb3eqD : D.factorization 3 = 1 := by
        rw [hexpD 3 (haqD 3 (by decide))]
        exact hb3eq'
      have htD : (((19200 : ℚ) / 12673) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 29 then 1 else (if p = 3 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 29
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 19
            rw [hexpD 19 (haqD 19 (by decide))]
            exact hf19
          · show (1 : ℕ) ≤ D.factorization 23
            rw [hexpD 23 (haqD 23 (by decide))]
            exact hf23)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 29 ({3, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 29 then 1 else (if p = 3 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((19200 : ℚ) / 12673) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 29 ({3, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3, 29} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 29 ≤ w20Kappa 11 ({3, 29} : Finset ℕ) 29
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 29 ≤ D.factorization 29 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 29
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({3, 29} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 11 ({3, 29} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 11 ({3, 29} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3, 29} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 29 ≤ w20Kappa 17 ({3, 29} : Finset ℕ) 29
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 29 ≤ D.factorization 29 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 29
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({3, 29} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 17 ({3, 29} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 17 ({3, 29} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((19200 : ℚ) / 12673) - w20Fprod (insert 29 ({3, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((19200 : ℚ) / 12673) - w20Fprod (insert 29 ({3, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)))) ≤ (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((19200 : ℚ) / 12673) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bqd_0086
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((19200 : ℝ) / 12673) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((19200 : ℚ) / 12673) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((19200 : ℝ) / 12673))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((19200 : ℝ) / 12673)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((19200 : ℝ) / 12673)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((19200 : ℚ) / 12673) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((20800 : ℚ) / 12673) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 29 then 1 else (if p = 3 then 2 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 29
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 19
            rw [hexpD 19 (haqD 19 (by decide))]
            exact hf19
          · show (1 : ℕ) ≤ D.factorization 23
            rw [hexpD 23 (haqD 23 (by decide))]
            exact hf23)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 29 ({3, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 29 then 1 else (if p = 3 then 2 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((20800 : ℚ) / 12673) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 29 ({3, 19, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({29} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 29 ≤ w20Kappa 11 ({29} : Finset ℕ) 29
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 29 ≤ D.factorization 29 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 29
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({29} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 11 ({29} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 11 ({29} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({29} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 29 ≤ w20Kappa 17 ({29} : Finset ℕ) 29
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 29 ≤ D.factorization 29 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 29
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({29} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 17 ({29} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 17 ({29} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((20800 : ℚ) / 12673) - w20Fprod (insert 29 ({3, 19, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((20800 : ℚ) / 12673) - w20Fprod (insert 29 ({3, 19, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)))) ≤ (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((20800 : ℚ) / 12673) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bqd_0087
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((20800 : ℝ) / 12673) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((20800 : ℚ) / 12673) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((20800 : ℝ) / 12673))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((20800 : ℝ) / 12673)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((20800 : ℝ) / 12673)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((20800 : ℚ) / 12673) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]

set_option maxHeartbeats 6400000 in
theorem w19gapB_qd_21 {M q D D' : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaB M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({11, 17, 19} : Finset ℕ)) (hqmem : q ∈ w12QsB) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hD'0 : D' ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hDeq
    exact hDne hDeq
  have hD'pos : 0 < D' := Nat.pos_of_ne_zero hD'0
  have hD'dvdM : D' ∣ M := by
    have h1 : q * D' ∣ q * M := by
      have htmp := hDdvdMq
      rw [hDeq, mul_comm M q] at htmp
      exact htmp
    exact Nat.dvd_of_mul_dvd_mul_left hq.pos h1
  have hqD' : ¬ q ∣ D' := fun h => hqnM (dvd_trans h hD'dvdM)
  have hdvdD2D : D' ∣ D := ⟨q, by rw [hDeq]; ring⟩
  have hdvdq : q ∣ D := ⟨D', hDeq⟩
  have hsuppD : D.primeFactors = insert q ({11, 17, 19} : Finset ℕ) := by
    rw [w20_suppD_qd hq hDeq hD'0 hDne, hS']
  have hbq : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ p : ℕ, p ≠ q → D.factorization p = D'.factorization p := by
    intro p hpq
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hpq h.symm), zero_add]
  have hqPV : q ∉ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsB] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hsubD' : D'.primeFactors ⊆ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    have h := Nat.primeFactors_mono hD'dvdM hMne
    rwa [w20_betaB_supp hβ hpmax hModd hM0] at h
  have hR0val : (3 * 3 * 3 * 23 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((3 * 3 * 3 * 23 : ℕ)).primeFactors = ({3, 23} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 3 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 23 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 3, 9, 23, 27, 69, 207, 621} ⊆ ((3 * 3 * 3 * 23 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (3 * 3 * 3 * 23 : ℕ) ∣ M / D' := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hD'dvdM) (Nat.pos_of_ne_zero hD'0)).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hD'dvdM]
    show ((3 * 3 * 3 * 23 : ℕ)).factorization p ≤ M.factorization p - D'.factorization p
    by_cases hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((3 * 3 * 3 * 23 : ℕ)).factorization 3 = 3 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 3 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
        have h3 : 3 ≤ M.factorization 3 := (le_trans (by norm_num) (w20_betaB_min3 hβ))
        omega
      · have h1 : ((3 * 3 * 3 * 23 : ℕ)).factorization 11 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((3 * 3 * 3 * 23 : ℕ)).factorization 17 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((3 * 3 * 3 * 23 : ℕ)).factorization 19 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((3 * 3 * 3 * 23 : ℕ)).factorization 23 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 23 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
        have h3 : 1 ≤ M.factorization 23 := (w20_betaB_min23 hβ)
        omega
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have hp19 : p ≠ 19 := by intro h; subst h; exact hpPV (by decide)
      have hp23 : p ≠ 23 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((3 * 3 * 3 * 23 : ℕ)).factorization p = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp11, hp17, hp19, hp23]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (3 * 3 * 3 * 23 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((3 * 3 * 3 * 23 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
    rw [hR0pf] at h1
    have h2 : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpD, hDne⟩
    rw [hsuppD] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h | h | h <;> first | (subst h; simp at hqPV) | norm_num at h
  have hR0dvdMq : (3 * 3 * 3 * 23 : ℕ) ∣ (M * q) / D := by
    have hdiv : (M * q) / D = M / D' := by
      rw [hDeq, mul_comm M q, Nat.mul_div_mul_left _ _ hq.pos]
    rw [hdiv]
    exact hR0dvd
  have hf11 : 1 ≤ D'.factorization 11 := by
    have hmem : 11 ∈ D'.primeFactors := by rw [hS']; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd11 : 11 ∣ D' := by
    have h1 : (11 : ℕ) ^ 1 ∣ D' := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hD'0).mpr hf11
    simpa using h1
  have hdvdD11 : 11 ∣ D := dvd_trans hdvd11 hdvdD2D
  have hf17 : 1 ≤ D'.factorization 17 := by
    have hmem : 17 ∈ D'.primeFactors := by rw [hS']; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd17 : 17 ∣ D' := by
    have h1 : (17 : ℕ) ^ 1 ∣ D' := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hD'0).mpr hf17
    simpa using h1
  have hdvdD17 : 17 ∣ D := dvd_trans hdvd17 hdvdD2D
  have hf19 : 1 ≤ D'.factorization 19 := by
    have hmem : 19 ∈ D'.primeFactors := by rw [hS']; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd19 : 19 ∣ D' := by
    have h1 : (19 : ℕ) ^ 1 ∣ D' := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hD'0).mpr hf19
    simpa using h1
  have hdvdD19 : 19 ∣ D := dvd_trans hdvd19 hdvdD2D
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  have hpart : ∀ c : ℕ, (∑ e ∈ D.divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
      (∑ e ∈ D.divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) = I D :=
    fun c => w20_sum_inv_split hD0 c
  have hfamQD : (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 * 23 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi (M * q) (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := (M * q)) (D := D) (R0 := (3 * 3 * 3 * 23 : ℕ)) (X := D) (mul_ne_zero hMne hq.ne_zero) hDne hDdvdMq hR0dvdMq (by norm_num) hdisj
    have h2 : (∑ s ∈ ((3 * 3 * 3 * 23 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((3 * 3 * 3 * 23 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((3 * 3 * 3 * 23 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((3 * 3 * 3 * 23 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 * 23 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 * 23 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) - (D : ℚ) * I D := by
      rw [← hsplit]
      ring
    linarith [h, h4, hσ]
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl
  · have htD : (((5184 : ℚ) / 3553) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 5 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else 1))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 5
          exact le_of_eq hbq.symm
        · show (1 : ℕ) ≤ D.factorization 11
          rw [hexpD 11 (haqD 11 (by decide))]
          exact hf11
        · show (1 : ℕ) ≤ D.factorization 17
          rw [hexpD 17 (haqD 17 (by decide))]
          exact hf17
        · show (1 : ℕ) ≤ D.factorization 19
          rw [hexpD 19 (haqD 19 (by decide))]
          exact hf19)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 5 ({11, 17, 19} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 5 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((5184 : ℚ) / 3553) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hBle1 : ∀ s ∈ ({3, 9} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 5 ({11, 17, 19} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := ({5} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 5 ≤ w20Kappa 3 ({5} : Finset ℕ) 5
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 5 ≤ D.factorization 5 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 5
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 3 ({5} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 ({5} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 3 ({5} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := ({5} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 5 ≤ w20Kappa 9 ({5} : Finset ℕ) 5
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 5 ≤ D.factorization 5 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 5
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 9 ({5} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 9 ({5} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 9 ({5} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (((5184 : ℚ) / 3553) - w20Fprod (insert 5 ({11, 17, 19} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, htD]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (((5184 : ℚ) / 3553) - w20Fprod (insert 5 ({11, 17, 19} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)))) ≤ (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfamQD]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((5184 : ℚ) / 3553) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bqd_0088
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      linarith [hmul, hD1]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((5184 : ℝ) / 3553) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((5184 : ℚ) / 3553) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((5184 : ℝ) / 3553))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((5184 : ℝ) / 3553)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((5184 : ℝ) / 3553)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((5184 : ℚ) / 3553) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have htD : (((34560 : ℚ) / 24871) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 7 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else 1))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 7
          exact le_of_eq hbq.symm
        · show (1 : ℕ) ≤ D.factorization 11
          rw [hexpD 11 (haqD 11 (by decide))]
          exact hf11
        · show (1 : ℕ) ≤ D.factorization 17
          rw [hexpD 17 (haqD 17 (by decide))]
          exact hf17
        · show (1 : ℕ) ≤ D.factorization 19
          rw [hexpD 19 (haqD 19 (by decide))]
          exact hf19)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 7 ({11, 17, 19} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 7 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((34560 : ℚ) / 24871) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hBle1 : ∀ s ∈ ({3, 9} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 7 ({11, 17, 19} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := ({7} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 ({7} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 7 ≤ D.factorization 7 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 7
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 3 ({7} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 ({7} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 3 ({7} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := ({7} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 9 ({7} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 7 ≤ D.factorization 7 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 7
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 9 ({7} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 9 ({7} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 9 ({7} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (((34560 : ℚ) / 24871) - w20Fprod (insert 7 ({11, 17, 19} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, htD]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (((34560 : ℚ) / 24871) - w20Fprod (insert 7 ({11, 17, 19} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)))) ≤ (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfamQD]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((34560 : ℚ) / 24871) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bqd_0089
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      linarith [hmul, hD1]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((34560 : ℝ) / 24871) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((34560 : ℚ) / 24871) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((34560 : ℝ) / 24871))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((34560 : ℝ) / 24871)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((34560 : ℝ) / 24871)) + 1 / 1000) ≤
        (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((34560 : ℚ) / 24871) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have htD : (((60480 : ℚ) / 46189) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 13 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else 1))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 13
          exact le_of_eq hbq.symm
        · show (1 : ℕ) ≤ D.factorization 11
          rw [hexpD 11 (haqD 11 (by decide))]
          exact hf11
        · show (1 : ℕ) ≤ D.factorization 17
          rw [hexpD 17 (haqD 17 (by decide))]
          exact hf17
        · show (1 : ℕ) ≤ D.factorization 19
          rw [hexpD 19 (haqD 19 (by decide))]
          exact hf19)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 13 ({11, 17, 19} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 13 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((60480 : ℚ) / 46189) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hBle1 : ∀ s ∈ ({3, 9} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 13 ({11, 17, 19} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := ({13} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 3 ({13} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 13 ≤ D.factorization 13 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 13
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 3 ({13} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 ({13} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 3 ({13} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := ({13} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 9 ({13} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 13 ≤ D.factorization 13 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 13
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 9 ({13} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 9 ({13} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 9 ({13} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (((60480 : ℚ) / 46189) - w20Fprod (insert 13 ({11, 17, 19} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, htD]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (((60480 : ℚ) / 46189) - w20Fprod (insert 13 ({11, 17, 19} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)))) ≤ (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfamQD]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((60480 : ℚ) / 46189) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bqd_0090
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      linarith [hmul, hD1]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((60480 : ℝ) / 46189) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((60480 : ℚ) / 46189) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((60480 : ℝ) / 46189))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((60480 : ℝ) / 46189)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((60480 : ℝ) / 46189)) + 1 / 1000) ≤
        (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((60480 : ℚ) / 46189) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have htD : (((129600 : ℚ) / 103037) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 29 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else 1))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 29
          exact le_of_eq hbq.symm
        · show (1 : ℕ) ≤ D.factorization 11
          rw [hexpD 11 (haqD 11 (by decide))]
          exact hf11
        · show (1 : ℕ) ≤ D.factorization 17
          rw [hexpD 17 (haqD 17 (by decide))]
          exact hf17
        · show (1 : ℕ) ≤ D.factorization 19
          rw [hexpD 19 (haqD 19 (by decide))]
          exact hf19)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 29 ({11, 17, 19} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 29 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((129600 : ℚ) / 103037) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hBle1 : ∀ s ∈ ({3, 9, 23, 27} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 29 ({11, 17, 19} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := ({29} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 29 ≤ w20Kappa 3 ({29} : Finset ℕ) 29
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 29 ≤ D.factorization 29 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 29
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 3 ({29} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 ({29} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 3 ({29} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := ({29} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 29 ≤ w20Kappa 9 ({29} : Finset ℕ) 29
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 29 ≤ D.factorization 29 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 29
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 9 ({29} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 9 ({29} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 9 ({29} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := ({29} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 29 ≤ w20Kappa 23 ({29} : Finset ℕ) 29
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 29 ≤ D.factorization 29 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 29
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 23 ({29} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 23 ({29} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 23 ({29} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 27) (C := ({29} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 29 ≤ w20Kappa 27 ({29} : Finset ℕ) 29
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 29 ≤ D.factorization 29 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 29
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 27 ({29} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 27 ({29} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 27 ({29} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9, 23, 27} : Finset ℕ), (s : ℚ) * (((129600 : ℚ) / 103037) - w20Fprod (insert 29 ({11, 17, 19} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 23, 27} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, htD]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 23, 27} : Finset ℕ), (s : ℚ) * (((129600 : ℚ) / 103037) - w20Fprod (insert 29 ({11, 17, 19} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)))) ≤ (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 23, 27} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfamQD]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((129600 : ℚ) / 103037) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bqd_0091
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      linarith [hmul, hD1]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((129600 : ℝ) / 103037) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((129600 : ℚ) / 103037) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((129600 : ℝ) / 103037))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((129600 : ℝ) / 103037)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((129600 : ℝ) / 103037)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((129600 : ℚ) / 103037) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]

set_option maxHeartbeats 6400000 in
theorem w19gapB_qd_22 {M q D D' : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaB M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({11, 17, 23} : Finset ℕ)) (hqmem : q ∈ w12QsB) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hD'0 : D' ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hDeq
    exact hDne hDeq
  have hD'pos : 0 < D' := Nat.pos_of_ne_zero hD'0
  have hD'dvdM : D' ∣ M := by
    have h1 : q * D' ∣ q * M := by
      have htmp := hDdvdMq
      rw [hDeq, mul_comm M q] at htmp
      exact htmp
    exact Nat.dvd_of_mul_dvd_mul_left hq.pos h1
  have hqD' : ¬ q ∣ D' := fun h => hqnM (dvd_trans h hD'dvdM)
  have hdvdD2D : D' ∣ D := ⟨q, by rw [hDeq]; ring⟩
  have hdvdq : q ∣ D := ⟨D', hDeq⟩
  have hsuppD : D.primeFactors = insert q ({11, 17, 23} : Finset ℕ) := by
    rw [w20_suppD_qd hq hDeq hD'0 hDne, hS']
  have hbq : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ p : ℕ, p ≠ q → D.factorization p = D'.factorization p := by
    intro p hpq
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hpq h.symm), zero_add]
  have hqPV : q ∉ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsB] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hsubD' : D'.primeFactors ⊆ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    have h := Nat.primeFactors_mono hD'dvdM hMne
    rwa [w20_betaB_supp hβ hpmax hModd hM0] at h
  have hR0val : (3 * 3 * 3 * 19 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((3 * 3 * 3 * 19 : ℕ)).primeFactors = ({3, 19} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 3 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 19 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 3, 9, 19, 27, 57, 171, 513} ⊆ ((3 * 3 * 3 * 19 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (3 * 3 * 3 * 19 : ℕ) ∣ M / D' := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hD'dvdM) (Nat.pos_of_ne_zero hD'0)).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hD'dvdM]
    show ((3 * 3 * 3 * 19 : ℕ)).factorization p ≤ M.factorization p - D'.factorization p
    by_cases hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((3 * 3 * 3 * 19 : ℕ)).factorization 3 = 3 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 3 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
        have h3 : 3 ≤ M.factorization 3 := (le_trans (by norm_num) (w20_betaB_min3 hβ))
        omega
      · have h1 : ((3 * 3 * 3 * 19 : ℕ)).factorization 11 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((3 * 3 * 3 * 19 : ℕ)).factorization 17 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((3 * 3 * 3 * 19 : ℕ)).factorization 19 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 19 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
        have h3 : 1 ≤ M.factorization 19 := (w20_betaB_min19 hβ)
        omega
      · have h1 : ((3 * 3 * 3 * 19 : ℕ)).factorization 23 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have hp19 : p ≠ 19 := by intro h; subst h; exact hpPV (by decide)
      have hp23 : p ≠ 23 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((3 * 3 * 3 * 19 : ℕ)).factorization p = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp11, hp17, hp19, hp23]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (3 * 3 * 3 * 19 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((3 * 3 * 3 * 19 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
    rw [hR0pf] at h1
    have h2 : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpD, hDne⟩
    rw [hsuppD] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h | h | h <;> first | (subst h; simp at hqPV) | norm_num at h
  have hR0dvdMq : (3 * 3 * 3 * 19 : ℕ) ∣ (M * q) / D := by
    have hdiv : (M * q) / D = M / D' := by
      rw [hDeq, mul_comm M q, Nat.mul_div_mul_left _ _ hq.pos]
    rw [hdiv]
    exact hR0dvd
  have hf11 : 1 ≤ D'.factorization 11 := by
    have hmem : 11 ∈ D'.primeFactors := by rw [hS']; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd11 : 11 ∣ D' := by
    have h1 : (11 : ℕ) ^ 1 ∣ D' := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hD'0).mpr hf11
    simpa using h1
  have hdvdD11 : 11 ∣ D := dvd_trans hdvd11 hdvdD2D
  have hf17 : 1 ≤ D'.factorization 17 := by
    have hmem : 17 ∈ D'.primeFactors := by rw [hS']; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd17 : 17 ∣ D' := by
    have h1 : (17 : ℕ) ^ 1 ∣ D' := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hD'0).mpr hf17
    simpa using h1
  have hdvdD17 : 17 ∣ D := dvd_trans hdvd17 hdvdD2D
  have hf23 : 1 ≤ D'.factorization 23 := by
    have hmem : 23 ∈ D'.primeFactors := by rw [hS']; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd23 : 23 ∣ D' := by
    have h1 : (23 : ℕ) ^ 1 ∣ D' := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hD'0).mpr hf23
    simpa using h1
  have hdvdD23 : 23 ∣ D := dvd_trans hdvd23 hdvdD2D
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  have hpart : ∀ c : ℕ, (∑ e ∈ D.divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
      (∑ e ∈ D.divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) = I D :=
    fun c => w20_sum_inv_split hD0 c
  have hfamQD : (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 * 19 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi (M * q) (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := (M * q)) (D := D) (R0 := (3 * 3 * 3 * 19 : ℕ)) (X := D) (mul_ne_zero hMne hq.ne_zero) hDne hDdvdMq hR0dvdMq (by norm_num) hdisj
    have h2 : (∑ s ∈ ((3 * 3 * 3 * 19 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((3 * 3 * 3 * 19 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((3 * 3 * 3 * 19 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((3 * 3 * 3 * 19 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 * 19 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 * 19 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) - (D : ℚ) * I D := by
      rw [← hsplit]
      ring
    linarith [h, h4, hσ]
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl
  · have htD : (((31104 : ℚ) / 21505) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 5 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 23 then 1 else 1))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 5
          exact le_of_eq hbq.symm
        · show (1 : ℕ) ≤ D.factorization 11
          rw [hexpD 11 (haqD 11 (by decide))]
          exact hf11
        · show (1 : ℕ) ≤ D.factorization 17
          rw [hexpD 17 (haqD 17 (by decide))]
          exact hf17
        · show (1 : ℕ) ≤ D.factorization 23
          rw [hexpD 23 (haqD 23 (by decide))]
          exact hf23)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 5 ({11, 17, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 5 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 23 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((31104 : ℚ) / 21505) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hBle1 : ∀ s ∈ ({3, 9, 19} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 5 ({11, 17, 23} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := ({5} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 5 ≤ w20Kappa 3 ({5} : Finset ℕ) 5
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 5 ≤ D.factorization 5 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 5
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 3 ({5} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 ({5} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 3 ({5} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := ({5} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 5 ≤ w20Kappa 9 ({5} : Finset ℕ) 5
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 5 ≤ D.factorization 5 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 5
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 9 ({5} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 9 ({5} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 9 ({5} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := ({5} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 5 ≤ w20Kappa 19 ({5} : Finset ℕ) 5
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 5 ≤ D.factorization 5 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 5
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 19 ({5} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 19 ({5} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 19 ({5} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9, 19} : Finset ℕ), (s : ℚ) * (((31104 : ℚ) / 21505) - w20Fprod (insert 5 ({11, 17, 23} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, htD]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 19} : Finset ℕ), (s : ℚ) * (((31104 : ℚ) / 21505) - w20Fprod (insert 5 ({11, 17, 23} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)))) ≤ (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 19 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfamQD]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((31104 : ℚ) / 21505) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bqd_0092
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      linarith [hmul, hD1]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((31104 : ℝ) / 21505) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((31104 : ℚ) / 21505) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((31104 : ℝ) / 21505))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((31104 : ℝ) / 21505)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((31104 : ℝ) / 21505)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((31104 : ℚ) / 21505) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have htD : (((41472 : ℚ) / 30107) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 7 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 23 then 1 else 1))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 7
          exact le_of_eq hbq.symm
        · show (1 : ℕ) ≤ D.factorization 11
          rw [hexpD 11 (haqD 11 (by decide))]
          exact hf11
        · show (1 : ℕ) ≤ D.factorization 17
          rw [hexpD 17 (haqD 17 (by decide))]
          exact hf17
        · show (1 : ℕ) ≤ D.factorization 23
          rw [hexpD 23 (haqD 23 (by decide))]
          exact hf23)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 7 ({11, 17, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 7 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 23 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((41472 : ℚ) / 30107) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hBle1 : ∀ s ∈ ({3, 9, 19} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 7 ({11, 17, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := ({7} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 ({7} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 7 ≤ D.factorization 7 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 7
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 3 ({7} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 ({7} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 3 ({7} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := ({7} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 9 ({7} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 7 ≤ D.factorization 7 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 7
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 9 ({7} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 9 ({7} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 9 ({7} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := ({7} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 19 ({7} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 7 ≤ D.factorization 7 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 7
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 19 ({7} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 19 ({7} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 19 ({7} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9, 19} : Finset ℕ), (s : ℚ) * (((41472 : ℚ) / 30107) - w20Fprod (insert 7 ({11, 17, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, htD]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 19} : Finset ℕ), (s : ℚ) * (((41472 : ℚ) / 30107) - w20Fprod (insert 7 ({11, 17, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)))) ≤ (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 19 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfamQD]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((41472 : ℚ) / 30107) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bqd_0093
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      linarith [hmul, hD1]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((41472 : ℝ) / 30107) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((41472 : ℚ) / 30107) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((41472 : ℝ) / 30107))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((41472 : ℝ) / 30107)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((41472 : ℝ) / 30107)) + 1 / 1000) ≤
        (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((41472 : ℚ) / 30107) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have htD : (((72576 : ℚ) / 55913) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 13 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 23 then 1 else 1))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 13
          exact le_of_eq hbq.symm
        · show (1 : ℕ) ≤ D.factorization 11
          rw [hexpD 11 (haqD 11 (by decide))]
          exact hf11
        · show (1 : ℕ) ≤ D.factorization 17
          rw [hexpD 17 (haqD 17 (by decide))]
          exact hf17
        · show (1 : ℕ) ≤ D.factorization 23
          rw [hexpD 23 (haqD 23 (by decide))]
          exact hf23)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 13 ({11, 17, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 13 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 23 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((72576 : ℚ) / 55913) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hBle1 : ∀ s ∈ ({3, 9, 19} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 13 ({11, 17, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := ({13} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 3 ({13} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 13 ≤ D.factorization 13 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 13
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 3 ({13} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 ({13} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 3 ({13} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := ({13} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 9 ({13} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 13 ≤ D.factorization 13 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 13
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 9 ({13} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 9 ({13} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 9 ({13} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := ({13} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 19 ({13} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 13 ≤ D.factorization 13 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 13
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 19 ({13} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 19 ({13} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 19 ({13} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9, 19} : Finset ℕ), (s : ℚ) * (((72576 : ℚ) / 55913) - w20Fprod (insert 13 ({11, 17, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, htD]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 19} : Finset ℕ), (s : ℚ) * (((72576 : ℚ) / 55913) - w20Fprod (insert 13 ({11, 17, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)))) ≤ (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 19 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfamQD]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((72576 : ℚ) / 55913) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bqd_0094
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      linarith [hmul, hD1]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((72576 : ℝ) / 55913) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((72576 : ℚ) / 55913) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((72576 : ℝ) / 55913))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((72576 : ℝ) / 55913)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((72576 : ℝ) / 55913)) + 1 / 1000) ≤
        (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((72576 : ℚ) / 55913) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have htD : (((155520 : ℚ) / 124729) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 29 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 23 then 1 else 1))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 29
          exact le_of_eq hbq.symm
        · show (1 : ℕ) ≤ D.factorization 11
          rw [hexpD 11 (haqD 11 (by decide))]
          exact hf11
        · show (1 : ℕ) ≤ D.factorization 17
          rw [hexpD 17 (haqD 17 (by decide))]
          exact hf17
        · show (1 : ℕ) ≤ D.factorization 23
          rw [hexpD 23 (haqD 23 (by decide))]
          exact hf23)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 29 ({11, 17, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 29 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 23 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((155520 : ℚ) / 124729) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hBle1 : ∀ s ∈ ({3, 9, 19, 27} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 29 ({11, 17, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := ({29} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 29 ≤ w20Kappa 3 ({29} : Finset ℕ) 29
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 29 ≤ D.factorization 29 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 29
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 3 ({29} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 ({29} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 3 ({29} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := ({29} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 29 ≤ w20Kappa 9 ({29} : Finset ℕ) 29
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 29 ≤ D.factorization 29 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 29
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 9 ({29} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 9 ({29} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 9 ({29} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := ({29} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 29 ≤ w20Kappa 19 ({29} : Finset ℕ) 29
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 29 ≤ D.factorization 29 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 29
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 19 ({29} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 19 ({29} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 19 ({29} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 27) (C := ({29} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 29 ≤ w20Kappa 27 ({29} : Finset ℕ) 29
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 29 ≤ D.factorization 29 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 29
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 27 ({29} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 27 ({29} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 27 ({29} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9, 19, 27} : Finset ℕ), (s : ℚ) * (((155520 : ℚ) / 124729) - w20Fprod (insert 29 ({11, 17, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 19, 27} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, htD]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 19, 27} : Finset ℕ), (s : ℚ) * (((155520 : ℚ) / 124729) - w20Fprod (insert 29 ({11, 17, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)))) ≤ (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 19, 27} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 19 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfamQD]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((155520 : ℚ) / 124729) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bqd_0095
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      linarith [hmul, hD1]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((155520 : ℝ) / 124729) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((155520 : ℚ) / 124729) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((155520 : ℝ) / 124729))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((155520 : ℝ) / 124729)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((155520 : ℝ) / 124729)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((155520 : ℚ) / 124729) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]

set_option maxHeartbeats 6400000 in
theorem w19gapB_qd_23 {M q D D' : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaB M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({11, 19, 23} : Finset ℕ)) (hqmem : q ∈ w12QsB) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hD'0 : D' ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hDeq
    exact hDne hDeq
  have hD'pos : 0 < D' := Nat.pos_of_ne_zero hD'0
  have hD'dvdM : D' ∣ M := by
    have h1 : q * D' ∣ q * M := by
      have htmp := hDdvdMq
      rw [hDeq, mul_comm M q] at htmp
      exact htmp
    exact Nat.dvd_of_mul_dvd_mul_left hq.pos h1
  have hqD' : ¬ q ∣ D' := fun h => hqnM (dvd_trans h hD'dvdM)
  have hdvdD2D : D' ∣ D := ⟨q, by rw [hDeq]; ring⟩
  have hdvdq : q ∣ D := ⟨D', hDeq⟩
  have hsuppD : D.primeFactors = insert q ({11, 19, 23} : Finset ℕ) := by
    rw [w20_suppD_qd hq hDeq hD'0 hDne, hS']
  have hbq : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ p : ℕ, p ≠ q → D.factorization p = D'.factorization p := by
    intro p hpq
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hpq h.symm), zero_add]
  have hqPV : q ∉ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsB] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hsubD' : D'.primeFactors ⊆ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    have h := Nat.primeFactors_mono hD'dvdM hMne
    rwa [w20_betaB_supp hβ hpmax hModd hM0] at h
  have hR0val : (3 * 3 * 3 * 17 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((3 * 3 * 3 * 17 : ℕ)).primeFactors = ({3, 17} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 3 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 17 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 3, 9, 17, 27, 51, 153, 459} ⊆ ((3 * 3 * 3 * 17 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (3 * 3 * 3 * 17 : ℕ) ∣ M / D' := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hD'dvdM) (Nat.pos_of_ne_zero hD'0)).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hD'dvdM]
    show ((3 * 3 * 3 * 17 : ℕ)).factorization p ≤ M.factorization p - D'.factorization p
    by_cases hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((3 * 3 * 3 * 17 : ℕ)).factorization 3 = 3 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 3 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
        have h3 : 3 ≤ M.factorization 3 := (le_trans (by norm_num) (w20_betaB_min3 hβ))
        omega
      · have h1 : ((3 * 3 * 3 * 17 : ℕ)).factorization 11 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((3 * 3 * 3 * 17 : ℕ)).factorization 17 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 17 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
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
    rw [hsuppD] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h | h | h <;> first | (subst h; simp at hqPV) | norm_num at h
  have hR0dvdMq : (3 * 3 * 3 * 17 : ℕ) ∣ (M * q) / D := by
    have hdiv : (M * q) / D = M / D' := by
      rw [hDeq, mul_comm M q, Nat.mul_div_mul_left _ _ hq.pos]
    rw [hdiv]
    exact hR0dvd
  have hf11 : 1 ≤ D'.factorization 11 := by
    have hmem : 11 ∈ D'.primeFactors := by rw [hS']; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd11 : 11 ∣ D' := by
    have h1 : (11 : ℕ) ^ 1 ∣ D' := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hD'0).mpr hf11
    simpa using h1
  have hdvdD11 : 11 ∣ D := dvd_trans hdvd11 hdvdD2D
  have hf19 : 1 ≤ D'.factorization 19 := by
    have hmem : 19 ∈ D'.primeFactors := by rw [hS']; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd19 : 19 ∣ D' := by
    have h1 : (19 : ℕ) ^ 1 ∣ D' := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hD'0).mpr hf19
    simpa using h1
  have hdvdD19 : 19 ∣ D := dvd_trans hdvd19 hdvdD2D
  have hf23 : 1 ≤ D'.factorization 23 := by
    have hmem : 23 ∈ D'.primeFactors := by rw [hS']; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd23 : 23 ∣ D' := by
    have h1 : (23 : ℕ) ^ 1 ∣ D' := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hD'0).mpr hf23
    simpa using h1
  have hdvdD23 : 23 ∣ D := dvd_trans hdvd23 hdvdD2D
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  have hpart : ∀ c : ℕ, (∑ e ∈ D.divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
      (∑ e ∈ D.divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) = I D :=
    fun c => w20_sum_inv_split hD0 c
  have hfamQD : (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 * 17 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi (M * q) (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := (M * q)) (D := D) (R0 := (3 * 3 * 3 * 17 : ℕ)) (X := D) (mul_ne_zero hMne hq.ne_zero) hDne hDdvdMq hR0dvdMq (by norm_num) hdisj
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
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl
  · have htD : (((6912 : ℚ) / 4807) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 5 then 1 else (if p = 11 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 5
          exact le_of_eq hbq.symm
        · show (1 : ℕ) ≤ D.factorization 11
          rw [hexpD 11 (haqD 11 (by decide))]
          exact hf11
        · show (1 : ℕ) ≤ D.factorization 19
          rw [hexpD 19 (haqD 19 (by decide))]
          exact hf19
        · show (1 : ℕ) ≤ D.factorization 23
          rw [hexpD 23 (haqD 23 (by decide))]
          exact hf23)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 5 ({11, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 5 then 1 else (if p = 11 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((6912 : ℚ) / 4807) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hBle1 : ∀ s ∈ ({3, 9, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 5 ({11, 19, 23} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := ({5} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 5 ≤ w20Kappa 3 ({5} : Finset ℕ) 5
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 5 ≤ D.factorization 5 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 5
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 3 ({5} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 3 ({5} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 3 ({5} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := ({5} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 5 ≤ w20Kappa 9 ({5} : Finset ℕ) 5
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 5 ≤ D.factorization 5 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 5
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 9 ({5} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 9 ({5} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 9 ({5} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({5} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 5 ≤ w20Kappa 17 ({5} : Finset ℕ) 5
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 5 ≤ D.factorization 5 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 5
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 17 ({5} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 17 ({5} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 17 ({5} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9, 17} : Finset ℕ), (s : ℚ) * (((6912 : ℚ) / 4807) - w20Fprod (insert 5 ({11, 19, 23} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, htD]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 17} : Finset ℕ), (s : ℚ) * (((6912 : ℚ) / 4807) - w20Fprod (insert 5 ({11, 19, 23} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)))) ≤ (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfamQD]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((6912 : ℚ) / 4807) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bqd_0096
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      linarith [hmul, hD1]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((6912 : ℝ) / 4807) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((6912 : ℚ) / 4807) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((6912 : ℝ) / 4807))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((6912 : ℝ) / 4807)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((6912 : ℝ) / 4807)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((6912 : ℚ) / 4807) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have htD : (((46080 : ℚ) / 33649) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 7 then 1 else (if p = 11 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 7
          exact le_of_eq hbq.symm
        · show (1 : ℕ) ≤ D.factorization 11
          rw [hexpD 11 (haqD 11 (by decide))]
          exact hf11
        · show (1 : ℕ) ≤ D.factorization 19
          rw [hexpD 19 (haqD 19 (by decide))]
          exact hf19
        · show (1 : ℕ) ≤ D.factorization 23
          rw [hexpD 23 (haqD 23 (by decide))]
          exact hf23)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 7 ({11, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 7 then 1 else (if p = 11 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((46080 : ℚ) / 33649) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hBle1 : ∀ s ∈ ({3, 9, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 7 ({11, 19, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := ({7} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 ({7} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 7 ≤ D.factorization 7 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 7
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 3 ({7} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 3 ({7} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 3 ({7} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := ({7} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 9 ({7} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 7 ≤ D.factorization 7 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 7
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 9 ({7} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 9 ({7} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 9 ({7} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({7} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 17 ({7} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 7 ≤ D.factorization 7 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 7
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 17 ({7} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 17 ({7} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 17 ({7} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9, 17} : Finset ℕ), (s : ℚ) * (((46080 : ℚ) / 33649) - w20Fprod (insert 7 ({11, 19, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, htD]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 17} : Finset ℕ), (s : ℚ) * (((46080 : ℚ) / 33649) - w20Fprod (insert 7 ({11, 19, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)))) ≤ (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfamQD]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((46080 : ℚ) / 33649) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bqd_0097
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      linarith [hmul, hD1]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((46080 : ℝ) / 33649) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((46080 : ℚ) / 33649) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((46080 : ℝ) / 33649))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((46080 : ℝ) / 33649)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((46080 : ℝ) / 33649)) + 1 / 1000) ≤
        (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((46080 : ℚ) / 33649) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have htD : (((80640 : ℚ) / 62491) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 13 then 1 else (if p = 11 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 13
          exact le_of_eq hbq.symm
        · show (1 : ℕ) ≤ D.factorization 11
          rw [hexpD 11 (haqD 11 (by decide))]
          exact hf11
        · show (1 : ℕ) ≤ D.factorization 19
          rw [hexpD 19 (haqD 19 (by decide))]
          exact hf19
        · show (1 : ℕ) ≤ D.factorization 23
          rw [hexpD 23 (haqD 23 (by decide))]
          exact hf23)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 13 ({11, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 13 then 1 else (if p = 11 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((80640 : ℚ) / 62491) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hBle1 : ∀ s ∈ ({3, 9, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 13 ({11, 19, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := ({13} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 3 ({13} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 13 ≤ D.factorization 13 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 13
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 3 ({13} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 3 ({13} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 3 ({13} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := ({13} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 9 ({13} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 13 ≤ D.factorization 13 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 13
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 9 ({13} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 9 ({13} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 9 ({13} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({13} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 17 ({13} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 13 ≤ D.factorization 13 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 13
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 17 ({13} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 17 ({13} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 17 ({13} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9, 17} : Finset ℕ), (s : ℚ) * (((80640 : ℚ) / 62491) - w20Fprod (insert 13 ({11, 19, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, htD]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 17} : Finset ℕ), (s : ℚ) * (((80640 : ℚ) / 62491) - w20Fprod (insert 13 ({11, 19, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)))) ≤ (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfamQD]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((80640 : ℚ) / 62491) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bqd_0098
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      linarith [hmul, hD1]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((80640 : ℝ) / 62491) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((80640 : ℚ) / 62491) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((80640 : ℝ) / 62491))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((80640 : ℝ) / 62491)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((80640 : ℝ) / 62491)) + 1 / 1000) ≤
        (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((80640 : ℚ) / 62491) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have htD : (((172800 : ℚ) / 139403) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 29 then 1 else (if p = 11 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 29
          exact le_of_eq hbq.symm
        · show (1 : ℕ) ≤ D.factorization 11
          rw [hexpD 11 (haqD 11 (by decide))]
          exact hf11
        · show (1 : ℕ) ≤ D.factorization 19
          rw [hexpD 19 (haqD 19 (by decide))]
          exact hf19
        · show (1 : ℕ) ≤ D.factorization 23
          rw [hexpD 23 (haqD 23 (by decide))]
          exact hf23)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 29 ({11, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 29 then 1 else (if p = 11 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((172800 : ℚ) / 139403) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hBle1 : ∀ s ∈ ({3, 9, 17, 27} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 29 ({11, 19, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := ({29} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 29 ≤ w20Kappa 3 ({29} : Finset ℕ) 29
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 29 ≤ D.factorization 29 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 29
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 3 ({29} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 3 ({29} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 3 ({29} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := ({29} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 29 ≤ w20Kappa 9 ({29} : Finset ℕ) 29
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 29 ≤ D.factorization 29 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 29
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 9 ({29} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 9 ({29} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 9 ({29} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({29} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 29 ≤ w20Kappa 17 ({29} : Finset ℕ) 29
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 29 ≤ D.factorization 29 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 29
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 17 ({29} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 17 ({29} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 17 ({29} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 27) (C := ({29} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 29 ≤ w20Kappa 27 ({29} : Finset ℕ) 29
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 29 ≤ D.factorization 29 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 29
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 27 ({29} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 27 ({29} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 27 ({29} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9, 17, 27} : Finset ℕ), (s : ℚ) * (((172800 : ℚ) / 139403) - w20Fprod (insert 29 ({11, 19, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 17, 27} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, htD]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 17, 27} : Finset ℕ), (s : ℚ) * (((172800 : ℚ) / 139403) - w20Fprod (insert 29 ({11, 19, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)))) ≤ (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 17, 27} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfamQD]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((172800 : ℚ) / 139403) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bqd_0099
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      linarith [hmul, hD1]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((172800 : ℝ) / 139403) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((172800 : ℚ) / 139403) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((172800 : ℝ) / 139403))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((172800 : ℝ) / 139403)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((172800 : ℝ) / 139403)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((172800 : ℚ) / 139403) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]




open Finset

set_option maxHeartbeats 6400000 in
theorem w19gapB_qd_24 {M q D D' : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaB M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({17, 19, 23} : Finset ℕ)) (hqmem : q ∈ w12QsB) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hD'0 : D' ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hDeq
    exact hDne hDeq
  have hD'pos : 0 < D' := Nat.pos_of_ne_zero hD'0
  have hD'dvdM : D' ∣ M := by
    have h1 : q * D' ∣ q * M := by
      have htmp := hDdvdMq
      rw [hDeq, mul_comm M q] at htmp
      exact htmp
    exact Nat.dvd_of_mul_dvd_mul_left hq.pos h1
  have hqD' : ¬ q ∣ D' := fun h => hqnM (dvd_trans h hD'dvdM)
  have hdvdD2D : D' ∣ D := ⟨q, by rw [hDeq]; ring⟩
  have hdvdq : q ∣ D := ⟨D', hDeq⟩
  have hsuppD : D.primeFactors = insert q ({17, 19, 23} : Finset ℕ) := by
    rw [w20_suppD_qd hq hDeq hD'0 hDne, hS']
  have hbq : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ p : ℕ, p ≠ q → D.factorization p = D'.factorization p := by
    intro p hpq
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hpq h.symm), zero_add]
  have hqPV : q ∉ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsB] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hsubD' : D'.primeFactors ⊆ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    have h := Nat.primeFactors_mono hD'dvdM hMne
    rwa [w20_betaB_supp hβ hpmax hModd hM0] at h
  have hR0val : (3 * 3 * 3 * 11 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((3 * 3 * 3 * 11 : ℕ)).primeFactors = ({3, 11} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 3 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 11 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 3, 9, 11, 27, 33, 99, 297} ⊆ ((3 * 3 * 3 * 11 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (3 * 3 * 3 * 11 : ℕ) ∣ M / D' := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hD'dvdM) (Nat.pos_of_ne_zero hD'0)).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hD'dvdM]
    show ((3 * 3 * 3 * 11 : ℕ)).factorization p ≤ M.factorization p - D'.factorization p
    by_cases hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((3 * 3 * 3 * 11 : ℕ)).factorization 3 = 3 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 3 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
        have h3 : 3 ≤ M.factorization 3 := (le_trans (by norm_num) (w20_betaB_min3 hβ))
        omega
      · have h1 : ((3 * 3 * 3 * 11 : ℕ)).factorization 11 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 11 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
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
    rw [hsuppD] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h | h | h <;> first | (subst h; simp at hqPV) | norm_num at h
  have hR0dvdMq : (3 * 3 * 3 * 11 : ℕ) ∣ (M * q) / D := by
    have hdiv : (M * q) / D = M / D' := by
      rw [hDeq, mul_comm M q, Nat.mul_div_mul_left _ _ hq.pos]
    rw [hdiv]
    exact hR0dvd
  have hf17 : 1 ≤ D'.factorization 17 := by
    have hmem : 17 ∈ D'.primeFactors := by rw [hS']; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd17 : 17 ∣ D' := by
    have h1 : (17 : ℕ) ^ 1 ∣ D' := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hD'0).mpr hf17
    simpa using h1
  have hdvdD17 : 17 ∣ D := dvd_trans hdvd17 hdvdD2D
  have hf19 : 1 ≤ D'.factorization 19 := by
    have hmem : 19 ∈ D'.primeFactors := by rw [hS']; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd19 : 19 ∣ D' := by
    have h1 : (19 : ℕ) ^ 1 ∣ D' := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hD'0).mpr hf19
    simpa using h1
  have hdvdD19 : 19 ∣ D := dvd_trans hdvd19 hdvdD2D
  have hf23 : 1 ≤ D'.factorization 23 := by
    have hmem : 23 ∈ D'.primeFactors := by rw [hS']; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd23 : 23 ∣ D' := by
    have h1 : (23 : ℕ) ^ 1 ∣ D' := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hD'0).mpr hf23
    simpa using h1
  have hdvdD23 : 23 ∣ D := dvd_trans hdvd23 hdvdD2D
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  have hpart : ∀ c : ℕ, (∑ e ∈ D.divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
      (∑ e ∈ D.divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) = I D :=
    fun c => w20_sum_inv_split hD0 c
  have hfamQD : (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 * 11 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi (M * q) (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := (M * q)) (D := D) (R0 := (3 * 3 * 3 * 11 : ℕ)) (X := D) (mul_ne_zero hMne hq.ne_zero) hDne hDdvdMq hR0dvdMq (by norm_num) hdisj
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
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl
  · have htD : (((10368 : ℚ) / 7429) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 5 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 5
          exact le_of_eq hbq.symm
        · show (1 : ℕ) ≤ D.factorization 17
          rw [hexpD 17 (haqD 17 (by decide))]
          exact hf17
        · show (1 : ℕ) ≤ D.factorization 19
          rw [hexpD 19 (haqD 19 (by decide))]
          exact hf19
        · show (1 : ℕ) ≤ D.factorization 23
          rw [hexpD 23 (haqD 23 (by decide))]
          exact hf23)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 5 ({17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 5 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((10368 : ℚ) / 7429) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hBle1 : ∀ s ∈ ({3, 9, 11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 5 ({17, 19, 23} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := ({5} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 5 ≤ w20Kappa 3 ({5} : Finset ℕ) 5
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 5 ≤ D.factorization 5 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 5
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 ({5} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 3 ({5} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 3 ({5} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := ({5} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 5 ≤ w20Kappa 9 ({5} : Finset ℕ) 5
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 5 ≤ D.factorization 5 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 5
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 9 ({5} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 9 ({5} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 9 ({5} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({5} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 5 ≤ w20Kappa 11 ({5} : Finset ℕ) 5
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 5 ≤ D.factorization 5 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 5
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 11 ({5} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 11 ({5} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 11 ({5} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9, 11} : Finset ℕ), (s : ℚ) * (((10368 : ℚ) / 7429) - w20Fprod (insert 5 ({17, 19, 23} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, htD]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 11} : Finset ℕ), (s : ℚ) * (((10368 : ℚ) / 7429) - w20Fprod (insert 5 ({17, 19, 23} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)))) ≤ (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfamQD]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((10368 : ℚ) / 7429) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bqd_0100
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      linarith [hmul, hD1]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((10368 : ℝ) / 7429) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((10368 : ℚ) / 7429) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((10368 : ℝ) / 7429))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((10368 : ℝ) / 7429)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((10368 : ℝ) / 7429)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((10368 : ℚ) / 7429) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have htD : (((69120 : ℚ) / 52003) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 7 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 7
          exact le_of_eq hbq.symm
        · show (1 : ℕ) ≤ D.factorization 17
          rw [hexpD 17 (haqD 17 (by decide))]
          exact hf17
        · show (1 : ℕ) ≤ D.factorization 19
          rw [hexpD 19 (haqD 19 (by decide))]
          exact hf19
        · show (1 : ℕ) ≤ D.factorization 23
          rw [hexpD 23 (haqD 23 (by decide))]
          exact hf23)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 7 ({17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 7 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((69120 : ℚ) / 52003) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hBle1 : ∀ s ∈ ({3, 9, 11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 7 ({17, 19, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := ({7} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 ({7} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 7 ≤ D.factorization 7 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 7
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 ({7} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 3 ({7} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 3 ({7} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := ({7} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 9 ({7} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 7 ≤ D.factorization 7 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 7
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 9 ({7} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 9 ({7} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 9 ({7} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({7} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 11 ({7} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 7 ≤ D.factorization 7 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 7
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 11 ({7} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 11 ({7} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 11 ({7} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9, 11} : Finset ℕ), (s : ℚ) * (((69120 : ℚ) / 52003) - w20Fprod (insert 7 ({17, 19, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, htD]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 11} : Finset ℕ), (s : ℚ) * (((69120 : ℚ) / 52003) - w20Fprod (insert 7 ({17, 19, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)))) ≤ (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfamQD]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((69120 : ℚ) / 52003) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bqd_0101
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      linarith [hmul, hD1]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((69120 : ℝ) / 52003) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((69120 : ℚ) / 52003) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((69120 : ℝ) / 52003))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((69120 : ℝ) / 52003)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((69120 : ℝ) / 52003)) + 1 / 1000) ≤
        (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((69120 : ℚ) / 52003) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have htD : (((120960 : ℚ) / 96577) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 13 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 13
          exact le_of_eq hbq.symm
        · show (1 : ℕ) ≤ D.factorization 17
          rw [hexpD 17 (haqD 17 (by decide))]
          exact hf17
        · show (1 : ℕ) ≤ D.factorization 19
          rw [hexpD 19 (haqD 19 (by decide))]
          exact hf19
        · show (1 : ℕ) ≤ D.factorization 23
          rw [hexpD 23 (haqD 23 (by decide))]
          exact hf23)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 13 ({17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 13 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((120960 : ℚ) / 96577) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hBle1 : ∀ s ∈ ({3, 9, 11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 13 ({17, 19, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := ({13} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 3 ({13} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 13 ≤ D.factorization 13 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 13
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 ({13} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 3 ({13} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 3 ({13} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := ({13} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 9 ({13} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 13 ≤ D.factorization 13 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 13
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 9 ({13} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 9 ({13} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 9 ({13} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({13} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 11 ({13} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 13 ≤ D.factorization 13 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 13
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 11 ({13} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 11 ({13} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 11 ({13} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9, 11} : Finset ℕ), (s : ℚ) * (((120960 : ℚ) / 96577) - w20Fprod (insert 13 ({17, 19, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, htD]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 11} : Finset ℕ), (s : ℚ) * (((120960 : ℚ) / 96577) - w20Fprod (insert 13 ({17, 19, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)))) ≤ (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfamQD]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((120960 : ℚ) / 96577) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bqd_0102
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      linarith [hmul, hD1]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((120960 : ℝ) / 96577) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((120960 : ℚ) / 96577) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((120960 : ℝ) / 96577))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((120960 : ℝ) / 96577)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((120960 : ℝ) / 96577)) + 1 / 1000) ≤
        (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((120960 : ℚ) / 96577) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have htD : (((259200 : ℚ) / 215441) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 29 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 29
          exact le_of_eq hbq.symm
        · show (1 : ℕ) ≤ D.factorization 17
          rw [hexpD 17 (haqD 17 (by decide))]
          exact hf17
        · show (1 : ℕ) ≤ D.factorization 19
          rw [hexpD 19 (haqD 19 (by decide))]
          exact hf19
        · show (1 : ℕ) ≤ D.factorization 23
          rw [hexpD 23 (haqD 23 (by decide))]
          exact hf23)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 29 ({17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 29 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((259200 : ℚ) / 215441) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hBle1 : ∀ s ∈ ({3, 9, 11, 27} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 29 ({17, 19, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := ({29} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 29 ≤ w20Kappa 3 ({29} : Finset ℕ) 29
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 29 ≤ D.factorization 29 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 29
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 ({29} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 3 ({29} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 3 ({29} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := ({29} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 29 ≤ w20Kappa 9 ({29} : Finset ℕ) 29
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 29 ≤ D.factorization 29 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 29
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 9 ({29} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 9 ({29} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 9 ({29} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({29} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 29 ≤ w20Kappa 11 ({29} : Finset ℕ) 29
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 29 ≤ D.factorization 29 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 29
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 11 ({29} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 11 ({29} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 11 ({29} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 27) (C := ({29} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · show e.factorization 29 ≤ w20Kappa 27 ({29} : Finset ℕ) 29
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 29 ≤ D.factorization 29 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 29
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 27 ({29} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 27 ({29} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 27 ({29} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9, 11, 27} : Finset ℕ), (s : ℚ) * (((259200 : ℚ) / 215441) - w20Fprod (insert 29 ({17, 19, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 11, 27} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, htD]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 11, 27} : Finset ℕ), (s : ℚ) * (((259200 : ℚ) / 215441) - w20Fprod (insert 29 ({17, 19, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)))) ≤ (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 11, 27} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfamQD]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((259200 : ℚ) / 215441) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bqd_0103
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      linarith [hmul, hD1]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((259200 : ℝ) / 215441) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((259200 : ℚ) / 215441) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((259200 : ℝ) / 215441))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((259200 : ℝ) / 215441)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((259200 : ℝ) / 215441)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((259200 : ℚ) / 215441) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]

set_option maxHeartbeats 6400000 in
theorem w19gapB_qd_25 {M q D D' : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaB M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({3, 11, 17, 19} : Finset ℕ)) (hqmem : q ∈ w12QsB) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hD'0 : D' ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hDeq
    exact hDne hDeq
  have hD'pos : 0 < D' := Nat.pos_of_ne_zero hD'0
  have hD'dvdM : D' ∣ M := by
    have h1 : q * D' ∣ q * M := by
      have htmp := hDdvdMq
      rw [hDeq, mul_comm M q] at htmp
      exact htmp
    exact Nat.dvd_of_mul_dvd_mul_left hq.pos h1
  have hqD' : ¬ q ∣ D' := fun h => hqnM (dvd_trans h hD'dvdM)
  have hdvdD2D : D' ∣ D := ⟨q, by rw [hDeq]; ring⟩
  have hdvdq : q ∣ D := ⟨D', hDeq⟩
  have hsuppD : D.primeFactors = insert q ({3, 11, 17, 19} : Finset ℕ) := by
    rw [w20_suppD_qd hq hDeq hD'0 hDne, hS']
  have hbq : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ p : ℕ, p ≠ q → D.factorization p = D'.factorization p := by
    intro p hpq
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hpq h.symm), zero_add]
  have hqPV : q ∉ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsB] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hsubD' : D'.primeFactors ⊆ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    have h := Nat.primeFactors_mono hD'dvdM hMne
    rwa [w20_betaB_supp hβ hpmax hModd hM0] at h
  have hR0val : (23 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((23 : ℕ)).primeFactors = ({23} : Finset ℕ) := by rw [Nat.Prime.primeFactors (show Nat.Prime 23 by norm_num)]
  have hDivList : {1, 23} ⊆ ((23 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (23 : ℕ) ∣ M / D' := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hD'dvdM) (Nat.pos_of_ne_zero hD'0)).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hD'dvdM]
    show ((23 : ℕ)).factorization p ≤ M.factorization p - D'.factorization p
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
        have h2 : D'.factorization 23 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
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
    rw [hsuppD] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl <;> rcases h2 with h | h | h | h | h <;> first | (subst h; simp at hqPV) | norm_num at h
  have hR0dvdMq : (23 : ℕ) ∣ (M * q) / D := by
    have hdiv : (M * q) / D = M / D' := by
      rw [hDeq, mul_comm M q, Nat.mul_div_mul_left _ _ hq.pos]
    rw [hdiv]
    exact hR0dvd
  have hf3 : 1 ≤ D'.factorization 3 := by
    have hmem : 3 ∈ D'.primeFactors := by rw [hS']; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd3 : 3 ∣ D' := by
    have h1 : (3 : ℕ) ^ 1 ∣ D' := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hD'0).mpr hf3
    simpa using h1
  have hdvdD3 : 3 ∣ D := dvd_trans hdvd3 hdvdD2D
  have hf11 : 1 ≤ D'.factorization 11 := by
    have hmem : 11 ∈ D'.primeFactors := by rw [hS']; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd11 : 11 ∣ D' := by
    have h1 : (11 : ℕ) ^ 1 ∣ D' := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hD'0).mpr hf11
    simpa using h1
  have hdvdD11 : 11 ∣ D := dvd_trans hdvd11 hdvdD2D
  have hf17 : 1 ≤ D'.factorization 17 := by
    have hmem : 17 ∈ D'.primeFactors := by rw [hS']; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd17 : 17 ∣ D' := by
    have h1 : (17 : ℕ) ^ 1 ∣ D' := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hD'0).mpr hf17
    simpa using h1
  have hdvdD17 : 17 ∣ D := dvd_trans hdvd17 hdvdD2D
  have hf19 : 1 ≤ D'.factorization 19 := by
    have hmem : 19 ∈ D'.primeFactors := by rw [hS']; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd19 : 19 ∣ D' := by
    have h1 : (19 : ℕ) ^ 1 ∣ D' := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hD'0).mpr hf19
    simpa using h1
  have hdvdD19 : 19 ∣ D := dvd_trans hdvd19 hdvdD2D
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  have hpart : ∀ c : ℕ, (∑ e ∈ D.divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
      (∑ e ∈ D.divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) = I D :=
    fun c => w20_sum_inv_split hD0 c
  have hfamQD : (D : ℚ) * (∑ s ∈ ((23 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi (M * q) (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := (M * q)) (D := D) (R0 := (23 : ℕ)) (X := D) (mul_ne_zero hMne hq.ne_zero) hDne hDdvdMq hR0dvdMq (by norm_num) hdisj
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
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl
  · by_cases hb3 : D.factorization 3 ≤ 1
    · have hb3eq' : D'.factorization 3 = 1 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have hb3eqD : D.factorization 3 = 1 := by
        rw [hexpD 3 (haqD 3 (by decide))]
        exact hb3eq'
      have htD : (((6912 : ℚ) / 3553) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 5 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 5
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17
          · show (1 : ℕ) ≤ D.factorization 19
            rw [hexpD 19 (haqD 19 (by decide))]
            exact hf19)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 5 ({3, 11, 17, 19} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 5 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((6912 : ℚ) / 3553) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({23} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval (insert 5 ({3, 11, 17, 19} : Finset ℕ)) ({3, 5} : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := ({3, 5} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
          · show e.factorization 5 ≤ w20Kappa 23 ({3, 5} : Finset ℕ) 5
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 5 ≤ D.factorization 5 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 5
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 23 ({3, 5} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 23 ({3, 5} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 23 ({3, 5} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 23 ({3, 5} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact hG3
      have hA1 : (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((6912 : ℚ) / 3553) - w20Bval (insert 5 ({3, 11, 17, 19} : Finset ℕ)) ({3, 5} : Finset ℕ) s)) ≤
          ∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((6912 : ℚ) / 3553) - w20Bval (insert 5 ({3, 11, 17, 19} : Finset ℕ)) ({3, 5} : Finset ℕ) s)) ≤ (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((6912 : ℚ) / 3553) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bqd_0104
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((6912 : ℝ) / 3553) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((6912 : ℚ) / 3553) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((6912 : ℝ) / 3553))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((6912 : ℝ) / 3553)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((6912 : ℝ) / 3553)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((6912 : ℚ) / 3553) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((7488 : ℚ) / 3553) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 5 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 5
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17
          · show (1 : ℕ) ≤ D.factorization 19
            rw [hexpD 19 (haqD 19 (by decide))]
            exact hf19)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 5 ({3, 11, 17, 19} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 5 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((7488 : ℚ) / 3553) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      exfalso
      have h2 : (2 : ℚ) ≤ (((7488 : ℚ) / 3553) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
  · by_cases hb3 : D.factorization 3 ≤ 1
    · have hb3eq' : D'.factorization 3 = 1 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have hb3eqD : D.factorization 3 = 1 := by
        rw [hexpD 3 (haqD 3 (by decide))]
        exact hb3eq'
      have htD : (((46080 : ℚ) / 24871) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 7 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 7
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17
          · show (1 : ℕ) ≤ D.factorization 19
            rw [hexpD 19 (haqD 19 (by decide))]
            exact hf19)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 7 ({3, 11, 17, 19} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 7 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((46080 : ℚ) / 24871) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({23} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval (insert 7 ({3, 11, 17, 19} : Finset ℕ)) ({3, 7} : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := ({3, 7} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
          · show e.factorization 7 ≤ w20Kappa 23 ({3, 7} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 7 ≤ D.factorization 7 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 7
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 23 ({3, 7} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 23 ({3, 7} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 23 ({3, 7} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 23 ({3, 7} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact hG3
      have hA1 : (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((46080 : ℚ) / 24871) - w20Bval (insert 7 ({3, 11, 17, 19} : Finset ℕ)) ({3, 7} : Finset ℕ) s)) ≤
          ∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((46080 : ℚ) / 24871) - w20Bval (insert 7 ({3, 11, 17, 19} : Finset ℕ)) ({3, 7} : Finset ℕ) s)) ≤ (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((46080 : ℚ) / 24871) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bqd_0105
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((46080 : ℝ) / 24871) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((46080 : ℚ) / 24871) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((46080 : ℝ) / 24871))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((46080 : ℝ) / 24871)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((46080 : ℝ) / 24871)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((46080 : ℚ) / 24871) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((49920 : ℚ) / 24871) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 7 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 7
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17
          · show (1 : ℕ) ≤ D.factorization 19
            rw [hexpD 19 (haqD 19 (by decide))]
            exact hf19)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 7 ({3, 11, 17, 19} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 7 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((49920 : ℚ) / 24871) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      exfalso
      have h2 : (2 : ℚ) ≤ (((49920 : ℚ) / 24871) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
  · by_cases hb3 : D.factorization 3 ≤ 1
    · have hb3eq' : D'.factorization 3 = 1 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have hb3eqD : D.factorization 3 = 1 := by
        rw [hexpD 3 (haqD 3 (by decide))]
        exact hb3eq'
      have htD : (((80640 : ℚ) / 46189) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 13 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 13
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17
          · show (1 : ℕ) ≤ D.factorization 19
            rw [hexpD 19 (haqD 19 (by decide))]
            exact hf19)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 13 ({3, 11, 17, 19} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 13 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((80640 : ℚ) / 46189) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({23} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval (insert 13 ({3, 11, 17, 19} : Finset ℕ)) ({3, 13} : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := ({3, 13} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
          · show e.factorization 13 ≤ w20Kappa 23 ({3, 13} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 13 ≤ D.factorization 13 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 13
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 23 ({3, 13} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 23 ({3, 13} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 23 ({3, 13} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 23 ({3, 13} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact hG3
      have hA1 : (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((80640 : ℚ) / 46189) - w20Bval (insert 13 ({3, 11, 17, 19} : Finset ℕ)) ({3, 13} : Finset ℕ) s)) ≤
          ∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((80640 : ℚ) / 46189) - w20Bval (insert 13 ({3, 11, 17, 19} : Finset ℕ)) ({3, 13} : Finset ℕ) s)) ≤ (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((80640 : ℚ) / 46189) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bqd_0106
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((80640 : ℝ) / 46189) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((80640 : ℚ) / 46189) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((80640 : ℝ) / 46189))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((80640 : ℝ) / 46189)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((80640 : ℝ) / 46189)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((80640 : ℚ) / 46189) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((6720 : ℚ) / 3553) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 13 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 13
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17
          · show (1 : ℕ) ≤ D.factorization 19
            rw [hexpD 19 (haqD 19 (by decide))]
            exact hf19)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 13 ({3, 11, 17, 19} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 13 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((6720 : ℚ) / 3553) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({23} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval (insert 13 ({3, 11, 17, 19} : Finset ℕ)) ({13} : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := ({13} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
          · show e.factorization 13 ≤ w20Kappa 23 ({13} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 13 ≤ D.factorization 13 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 13
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 23 ({13} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 23 ({13} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 23 ({13} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 23 ({13} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact hG3
      have hA1 : (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((6720 : ℚ) / 3553) - w20Bval (insert 13 ({3, 11, 17, 19} : Finset ℕ)) ({13} : Finset ℕ) s)) ≤
          ∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((6720 : ℚ) / 3553) - w20Bval (insert 13 ({3, 11, 17, 19} : Finset ℕ)) ({13} : Finset ℕ) s)) ≤ (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((6720 : ℚ) / 3553) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bqd_0107
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((6720 : ℝ) / 3553) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((6720 : ℚ) / 3553) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((6720 : ℝ) / 3553))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((6720 : ℝ) / 3553)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((6720 : ℝ) / 3553)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((6720 : ℚ) / 3553) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
  · by_cases hb3 : D.factorization 3 ≤ 1
    · have hb3eq' : D'.factorization 3 = 1 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have hb3eqD : D.factorization 3 = 1 := by
        rw [hexpD 3 (haqD 3 (by decide))]
        exact hb3eq'
      have htD : (((172800 : ℚ) / 103037) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 29 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 29
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17
          · show (1 : ℕ) ≤ D.factorization 19
            rw [hexpD 19 (haqD 19 (by decide))]
            exact hf19)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 29 ({3, 11, 17, 19} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 29 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((172800 : ℚ) / 103037) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({23} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval (insert 29 ({3, 11, 17, 19} : Finset ℕ)) ({3, 29} : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := ({3, 29} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
          · show e.factorization 29 ≤ w20Kappa 23 ({3, 29} : Finset ℕ) 29
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 29 ≤ D.factorization 29 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 29
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 23 ({3, 29} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 23 ({3, 29} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 23 ({3, 29} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 23 ({3, 29} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact hG3
      have hA1 : (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((172800 : ℚ) / 103037) - w20Bval (insert 29 ({3, 11, 17, 19} : Finset ℕ)) ({3, 29} : Finset ℕ) s)) ≤
          ∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((172800 : ℚ) / 103037) - w20Bval (insert 29 ({3, 11, 17, 19} : Finset ℕ)) ({3, 29} : Finset ℕ) s)) ≤ (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((172800 : ℚ) / 103037) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bqd_0108
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((172800 : ℝ) / 103037) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((172800 : ℚ) / 103037) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((172800 : ℝ) / 103037))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((172800 : ℝ) / 103037)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((172800 : ℝ) / 103037)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((172800 : ℚ) / 103037) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((187200 : ℚ) / 103037) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 29 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 29
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17
          · show (1 : ℕ) ≤ D.factorization 19
            rw [hexpD 19 (haqD 19 (by decide))]
            exact hf19)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 29 ({3, 11, 17, 19} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 29 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((187200 : ℚ) / 103037) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({23} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval (insert 29 ({3, 11, 17, 19} : Finset ℕ)) ({29} : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := ({29} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
          · show e.factorization 29 ≤ w20Kappa 23 ({29} : Finset ℕ) 29
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 29 ≤ D.factorization 29 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 29
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 23 ({29} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 23 ({29} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 23 ({29} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 23 ({29} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact hG3
      have hA1 : (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((187200 : ℚ) / 103037) - w20Bval (insert 29 ({3, 11, 17, 19} : Finset ℕ)) ({29} : Finset ℕ) s)) ≤
          ∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((187200 : ℚ) / 103037) - w20Bval (insert 29 ({3, 11, 17, 19} : Finset ℕ)) ({29} : Finset ℕ) s)) ≤ (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((187200 : ℚ) / 103037) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bqd_0109
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((187200 : ℝ) / 103037) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((187200 : ℚ) / 103037) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((187200 : ℝ) / 103037))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((187200 : ℝ) / 103037)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((187200 : ℝ) / 103037)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((187200 : ℚ) / 103037) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]

set_option maxHeartbeats 6400000 in
theorem w19gapB_qd_26 {M q D D' : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaB M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({3, 11, 17, 23} : Finset ℕ)) (hqmem : q ∈ w12QsB) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hD'0 : D' ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hDeq
    exact hDne hDeq
  have hD'pos : 0 < D' := Nat.pos_of_ne_zero hD'0
  have hD'dvdM : D' ∣ M := by
    have h1 : q * D' ∣ q * M := by
      have htmp := hDdvdMq
      rw [hDeq, mul_comm M q] at htmp
      exact htmp
    exact Nat.dvd_of_mul_dvd_mul_left hq.pos h1
  have hqD' : ¬ q ∣ D' := fun h => hqnM (dvd_trans h hD'dvdM)
  have hdvdD2D : D' ∣ D := ⟨q, by rw [hDeq]; ring⟩
  have hdvdq : q ∣ D := ⟨D', hDeq⟩
  have hsuppD : D.primeFactors = insert q ({3, 11, 17, 23} : Finset ℕ) := by
    rw [w20_suppD_qd hq hDeq hD'0 hDne, hS']
  have hbq : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ p : ℕ, p ≠ q → D.factorization p = D'.factorization p := by
    intro p hpq
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hpq h.symm), zero_add]
  have hqPV : q ∉ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsB] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hsubD' : D'.primeFactors ⊆ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    have h := Nat.primeFactors_mono hD'dvdM hMne
    rwa [w20_betaB_supp hβ hpmax hModd hM0] at h
  have hR0val : (19 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((19 : ℕ)).primeFactors = ({19} : Finset ℕ) := by rw [Nat.Prime.primeFactors (show Nat.Prime 19 by norm_num)]
  have hDivList : {1, 19} ⊆ ((19 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (19 : ℕ) ∣ M / D' := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hD'dvdM) (Nat.pos_of_ne_zero hD'0)).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hD'dvdM]
    show ((19 : ℕ)).factorization p ≤ M.factorization p - D'.factorization p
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
        have h2 : D'.factorization 19 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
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
    rw [hsuppD] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl <;> rcases h2 with h | h | h | h | h <;> first | (subst h; simp at hqPV) | norm_num at h
  have hR0dvdMq : (19 : ℕ) ∣ (M * q) / D := by
    have hdiv : (M * q) / D = M / D' := by
      rw [hDeq, mul_comm M q, Nat.mul_div_mul_left _ _ hq.pos]
    rw [hdiv]
    exact hR0dvd
  have hf3 : 1 ≤ D'.factorization 3 := by
    have hmem : 3 ∈ D'.primeFactors := by rw [hS']; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd3 : 3 ∣ D' := by
    have h1 : (3 : ℕ) ^ 1 ∣ D' := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hD'0).mpr hf3
    simpa using h1
  have hdvdD3 : 3 ∣ D := dvd_trans hdvd3 hdvdD2D
  have hf11 : 1 ≤ D'.factorization 11 := by
    have hmem : 11 ∈ D'.primeFactors := by rw [hS']; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd11 : 11 ∣ D' := by
    have h1 : (11 : ℕ) ^ 1 ∣ D' := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hD'0).mpr hf11
    simpa using h1
  have hdvdD11 : 11 ∣ D := dvd_trans hdvd11 hdvdD2D
  have hf17 : 1 ≤ D'.factorization 17 := by
    have hmem : 17 ∈ D'.primeFactors := by rw [hS']; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd17 : 17 ∣ D' := by
    have h1 : (17 : ℕ) ^ 1 ∣ D' := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hD'0).mpr hf17
    simpa using h1
  have hdvdD17 : 17 ∣ D := dvd_trans hdvd17 hdvdD2D
  have hf23 : 1 ≤ D'.factorization 23 := by
    have hmem : 23 ∈ D'.primeFactors := by rw [hS']; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd23 : 23 ∣ D' := by
    have h1 : (23 : ℕ) ^ 1 ∣ D' := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hD'0).mpr hf23
    simpa using h1
  have hdvdD23 : 23 ∣ D := dvd_trans hdvd23 hdvdD2D
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  have hpart : ∀ c : ℕ, (∑ e ∈ D.divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
      (∑ e ∈ D.divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) = I D :=
    fun c => w20_sum_inv_split hD0 c
  have hfamQD : (D : ℚ) * (∑ s ∈ ((19 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi (M * q) (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := (M * q)) (D := D) (R0 := (19 : ℕ)) (X := D) (mul_ne_zero hMne hq.ne_zero) hDne hDdvdMq hR0dvdMq (by norm_num) hdisj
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
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl
  · by_cases hb3 : D.factorization 3 ≤ 1
    · have hb3eq' : D'.factorization 3 = 1 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have hb3eqD : D.factorization 3 = 1 := by
        rw [hexpD 3 (haqD 3 (by decide))]
        exact hb3eq'
      have htD : (((41472 : ℚ) / 21505) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 5 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 23 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 5
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17
          · show (1 : ℕ) ≤ D.factorization 23
            rw [hexpD 23 (haqD 23 (by decide))]
            exact hf23)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 5 ({3, 11, 17, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 5 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 23 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((41472 : ℚ) / 21505) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({19} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 5 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := ({3, 5} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
          · show e.factorization 5 ≤ w20Kappa 19 ({3, 5} : Finset ℕ) 5
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 5 ≤ D.factorization 5 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 5
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 19 ({3, 5} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 19 ({3, 5} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 19 ({3, 5} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 19 ({3, 5} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((41472 : ℚ) / 21505) - w20Fprod (insert 5 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)))) ≤
          ∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((41472 : ℚ) / 21505) - w20Fprod (insert 5 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)))) ≤ (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((19 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((41472 : ℚ) / 21505) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bqd_0110
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((41472 : ℝ) / 21505) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((41472 : ℚ) / 21505) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((41472 : ℝ) / 21505))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((41472 : ℝ) / 21505)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((41472 : ℝ) / 21505)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((41472 : ℚ) / 21505) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((44928 : ℚ) / 21505) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 5 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 23 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 5
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17
          · show (1 : ℕ) ≤ D.factorization 23
            rw [hexpD 23 (haqD 23 (by decide))]
            exact hf23)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 5 ({3, 11, 17, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 5 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 23 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((44928 : ℚ) / 21505) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      exfalso
      have h2 : (2 : ℚ) ≤ (((44928 : ℚ) / 21505) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
  · by_cases hb3 : D.factorization 3 ≤ 1
    · have hb3eq' : D'.factorization 3 = 1 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have hb3eqD : D.factorization 3 = 1 := by
        rw [hexpD 3 (haqD 3 (by decide))]
        exact hb3eq'
      have htD : (((55296 : ℚ) / 30107) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 7 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 23 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 7
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17
          · show (1 : ℕ) ≤ D.factorization 23
            rw [hexpD 23 (haqD 23 (by decide))]
            exact hf23)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 7 ({3, 11, 17, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 7 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 23 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((55296 : ℚ) / 30107) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({19} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 7 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa s ({3, 7} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := ({3, 7} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
          · show e.factorization 7 ≤ w20Kappa 19 ({3, 7} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 7 ≤ D.factorization 7 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 7
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 19 ({3, 7} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 19 ({3, 7} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 19 ({3, 7} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 19 ({3, 7} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((55296 : ℚ) / 30107) - w20Fprod (insert 7 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa s ({3, 7} : Finset ℕ)))) ≤
          ∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((55296 : ℚ) / 30107) - w20Fprod (insert 7 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa s ({3, 7} : Finset ℕ)))) ≤ (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((19 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((55296 : ℚ) / 30107) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bqd_0111
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((55296 : ℝ) / 30107) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((55296 : ℚ) / 30107) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((55296 : ℝ) / 30107))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((55296 : ℝ) / 30107)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((55296 : ℝ) / 30107)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((55296 : ℚ) / 30107) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((59904 : ℚ) / 30107) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 7 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 23 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 7
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17
          · show (1 : ℕ) ≤ D.factorization 23
            rw [hexpD 23 (haqD 23 (by decide))]
            exact hf23)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 7 ({3, 11, 17, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 7 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 23 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((59904 : ℚ) / 30107) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({19} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 7 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := ({7} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
          · show e.factorization 7 ≤ w20Kappa 19 ({7} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 7 ≤ D.factorization 7 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 7
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 19 ({7} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 19 ({7} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 19 ({7} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 19 ({7} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((59904 : ℚ) / 30107) - w20Fprod (insert 7 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)))) ≤
          ∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((59904 : ℚ) / 30107) - w20Fprod (insert 7 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)))) ≤ (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((19 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((59904 : ℚ) / 30107) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bqd_0112
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((59904 : ℝ) / 30107) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((59904 : ℚ) / 30107) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((59904 : ℝ) / 30107))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((59904 : ℝ) / 30107)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((59904 : ℝ) / 30107)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((59904 : ℚ) / 30107) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
  · by_cases hb3 : D.factorization 3 ≤ 1
    · have hb3eq' : D'.factorization 3 = 1 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have hb3eqD : D.factorization 3 = 1 := by
        rw [hexpD 3 (haqD 3 (by decide))]
        exact hb3eq'
      have htD : (((96768 : ℚ) / 55913) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 13 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 23 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 13
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17
          · show (1 : ℕ) ≤ D.factorization 23
            rw [hexpD 23 (haqD 23 (by decide))]
            exact hf23)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 13 ({3, 11, 17, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 13 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 23 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((96768 : ℚ) / 55913) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({19} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 13 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa s ({3, 13} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := ({3, 13} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
          · show e.factorization 13 ≤ w20Kappa 19 ({3, 13} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 13 ≤ D.factorization 13 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 13
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 19 ({3, 13} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 19 ({3, 13} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 19 ({3, 13} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 19 ({3, 13} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((96768 : ℚ) / 55913) - w20Fprod (insert 13 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa s ({3, 13} : Finset ℕ)))) ≤
          ∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((96768 : ℚ) / 55913) - w20Fprod (insert 13 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa s ({3, 13} : Finset ℕ)))) ≤ (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((19 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((96768 : ℚ) / 55913) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bqd_0113
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((96768 : ℝ) / 55913) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((96768 : ℚ) / 55913) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((96768 : ℝ) / 55913))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((96768 : ℝ) / 55913)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((96768 : ℝ) / 55913)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((96768 : ℚ) / 55913) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((8064 : ℚ) / 4301) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 13 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 23 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 13
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17
          · show (1 : ℕ) ≤ D.factorization 23
            rw [hexpD 23 (haqD 23 (by decide))]
            exact hf23)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 13 ({3, 11, 17, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 13 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 23 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((8064 : ℚ) / 4301) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({19} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 13 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := ({13} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
          · show e.factorization 13 ≤ w20Kappa 19 ({13} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 13 ≤ D.factorization 13 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 13
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 19 ({13} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 19 ({13} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 19 ({13} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 19 ({13} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((8064 : ℚ) / 4301) - w20Fprod (insert 13 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)))) ≤
          ∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((8064 : ℚ) / 4301) - w20Fprod (insert 13 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)))) ≤ (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((19 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((8064 : ℚ) / 4301) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bqd_0114
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((8064 : ℝ) / 4301) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((8064 : ℚ) / 4301) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((8064 : ℝ) / 4301))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((8064 : ℝ) / 4301)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((8064 : ℝ) / 4301)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((8064 : ℚ) / 4301) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
  · by_cases hb3 : D.factorization 3 ≤ 1
    · have hb3eq' : D'.factorization 3 = 1 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have hb3eqD : D.factorization 3 = 1 := by
        rw [hexpD 3 (haqD 3 (by decide))]
        exact hb3eq'
      have htD : (((207360 : ℚ) / 124729) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 29 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 23 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 29
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17
          · show (1 : ℕ) ≤ D.factorization 23
            rw [hexpD 23 (haqD 23 (by decide))]
            exact hf23)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 29 ({3, 11, 17, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 29 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 23 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((207360 : ℚ) / 124729) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({19} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 29 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := ({3, 29} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
          · show e.factorization 29 ≤ w20Kappa 19 ({3, 29} : Finset ℕ) 29
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 29 ≤ D.factorization 29 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 29
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 19 ({3, 29} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 19 ({3, 29} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 19 ({3, 29} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 19 ({3, 29} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((207360 : ℚ) / 124729) - w20Fprod (insert 29 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)))) ≤
          ∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((207360 : ℚ) / 124729) - w20Fprod (insert 29 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)))) ≤ (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((19 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((207360 : ℚ) / 124729) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bqd_0115
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((207360 : ℝ) / 124729) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((207360 : ℚ) / 124729) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((207360 : ℝ) / 124729))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((207360 : ℝ) / 124729)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((207360 : ℝ) / 124729)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((207360 : ℚ) / 124729) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((224640 : ℚ) / 124729) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 29 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 23 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 29
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17
          · show (1 : ℕ) ≤ D.factorization 23
            rw [hexpD 23 (haqD 23 (by decide))]
            exact hf23)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 29 ({3, 11, 17, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 29 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 23 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((224640 : ℚ) / 124729) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({19} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 29 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := ({29} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
          · show e.factorization 29 ≤ w20Kappa 19 ({29} : Finset ℕ) 29
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 29 ≤ D.factorization 29 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 29
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 19 ({29} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 19 ({29} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 19 ({29} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 19 ({29} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((224640 : ℚ) / 124729) - w20Fprod (insert 29 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)))) ≤
          ∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((224640 : ℚ) / 124729) - w20Fprod (insert 29 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)))) ≤ (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((19 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((224640 : ℚ) / 124729) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bqd_0116
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((224640 : ℝ) / 124729) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((224640 : ℚ) / 124729) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((224640 : ℝ) / 124729))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((224640 : ℝ) / 124729)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((224640 : ℝ) / 124729)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((224640 : ℚ) / 124729) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]

set_option maxHeartbeats 6400000 in
theorem w19gapB_qd_27 {M q D D' : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaB M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({3, 11, 19, 23} : Finset ℕ)) (hqmem : q ∈ w12QsB) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hD'0 : D' ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hDeq
    exact hDne hDeq
  have hD'pos : 0 < D' := Nat.pos_of_ne_zero hD'0
  have hD'dvdM : D' ∣ M := by
    have h1 : q * D' ∣ q * M := by
      have htmp := hDdvdMq
      rw [hDeq, mul_comm M q] at htmp
      exact htmp
    exact Nat.dvd_of_mul_dvd_mul_left hq.pos h1
  have hqD' : ¬ q ∣ D' := fun h => hqnM (dvd_trans h hD'dvdM)
  have hdvdD2D : D' ∣ D := ⟨q, by rw [hDeq]; ring⟩
  have hdvdq : q ∣ D := ⟨D', hDeq⟩
  have hsuppD : D.primeFactors = insert q ({3, 11, 19, 23} : Finset ℕ) := by
    rw [w20_suppD_qd hq hDeq hD'0 hDne, hS']
  have hbq : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ p : ℕ, p ≠ q → D.factorization p = D'.factorization p := by
    intro p hpq
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hpq h.symm), zero_add]
  have hqPV : q ∉ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsB] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hsubD' : D'.primeFactors ⊆ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    have h := Nat.primeFactors_mono hD'dvdM hMne
    rwa [w20_betaB_supp hβ hpmax hModd hM0] at h
  have hR0val : (17 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((17 : ℕ)).primeFactors = ({17} : Finset ℕ) := by rw [Nat.Prime.primeFactors (show Nat.Prime 17 by norm_num)]
  have hDivList : {1, 17} ⊆ ((17 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (17 : ℕ) ∣ M / D' := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hD'dvdM) (Nat.pos_of_ne_zero hD'0)).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hD'dvdM]
    show ((17 : ℕ)).factorization p ≤ M.factorization p - D'.factorization p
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
        have h2 : D'.factorization 17 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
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
    rw [hsuppD] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl <;> rcases h2 with h | h | h | h | h <;> first | (subst h; simp at hqPV) | norm_num at h
  have hR0dvdMq : (17 : ℕ) ∣ (M * q) / D := by
    have hdiv : (M * q) / D = M / D' := by
      rw [hDeq, mul_comm M q, Nat.mul_div_mul_left _ _ hq.pos]
    rw [hdiv]
    exact hR0dvd
  have hf3 : 1 ≤ D'.factorization 3 := by
    have hmem : 3 ∈ D'.primeFactors := by rw [hS']; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd3 : 3 ∣ D' := by
    have h1 : (3 : ℕ) ^ 1 ∣ D' := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hD'0).mpr hf3
    simpa using h1
  have hdvdD3 : 3 ∣ D := dvd_trans hdvd3 hdvdD2D
  have hf11 : 1 ≤ D'.factorization 11 := by
    have hmem : 11 ∈ D'.primeFactors := by rw [hS']; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd11 : 11 ∣ D' := by
    have h1 : (11 : ℕ) ^ 1 ∣ D' := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hD'0).mpr hf11
    simpa using h1
  have hdvdD11 : 11 ∣ D := dvd_trans hdvd11 hdvdD2D
  have hf19 : 1 ≤ D'.factorization 19 := by
    have hmem : 19 ∈ D'.primeFactors := by rw [hS']; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd19 : 19 ∣ D' := by
    have h1 : (19 : ℕ) ^ 1 ∣ D' := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hD'0).mpr hf19
    simpa using h1
  have hdvdD19 : 19 ∣ D := dvd_trans hdvd19 hdvdD2D
  have hf23 : 1 ≤ D'.factorization 23 := by
    have hmem : 23 ∈ D'.primeFactors := by rw [hS']; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd23 : 23 ∣ D' := by
    have h1 : (23 : ℕ) ^ 1 ∣ D' := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hD'0).mpr hf23
    simpa using h1
  have hdvdD23 : 23 ∣ D := dvd_trans hdvd23 hdvdD2D
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  have hpart : ∀ c : ℕ, (∑ e ∈ D.divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
      (∑ e ∈ D.divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) = I D :=
    fun c => w20_sum_inv_split hD0 c
  have hfamQD : (D : ℚ) * (∑ s ∈ ((17 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi (M * q) (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := (M * q)) (D := D) (R0 := (17 : ℕ)) (X := D) (mul_ne_zero hMne hq.ne_zero) hDne hDdvdMq hR0dvdMq (by norm_num) hdisj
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
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl
  · by_cases hb3 : D.factorization 3 ≤ 1
    · have hb3eq' : D'.factorization 3 = 1 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have hb3eqD : D.factorization 3 = 1 := by
        rw [hexpD 3 (haqD 3 (by decide))]
        exact hb3eq'
      have htD : (((9216 : ℚ) / 4807) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 5 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 5
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 19
            rw [hexpD 19 (haqD 19 (by decide))]
            exact hf19
          · show (1 : ℕ) ≤ D.factorization 23
            rw [hexpD 23 (haqD 23 (by decide))]
            exact hf23)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 5 ({3, 11, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 5 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((9216 : ℚ) / 4807) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 5 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3, 5} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
          · show e.factorization 5 ≤ w20Kappa 17 ({3, 5} : Finset ℕ) 5
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 5 ≤ D.factorization 5 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 5
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({3, 5} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 ({3, 5} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 17 ({3, 5} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 17 ({3, 5} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((9216 : ℚ) / 4807) - w20Fprod (insert 5 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)))) ≤
          ∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((9216 : ℚ) / 4807) - w20Fprod (insert 5 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)))) ≤ (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((9216 : ℚ) / 4807) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bqd_0117
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((9216 : ℝ) / 4807) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((9216 : ℚ) / 4807) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((9216 : ℝ) / 4807))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((9216 : ℝ) / 4807)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((9216 : ℝ) / 4807)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((9216 : ℚ) / 4807) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((9984 : ℚ) / 4807) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 5 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 5
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 19
            rw [hexpD 19 (haqD 19 (by decide))]
            exact hf19
          · show (1 : ℕ) ≤ D.factorization 23
            rw [hexpD 23 (haqD 23 (by decide))]
            exact hf23)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 5 ({3, 11, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 5 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((9984 : ℚ) / 4807) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      exfalso
      have h2 : (2 : ℚ) ≤ (((9984 : ℚ) / 4807) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
  · by_cases hb3 : D.factorization 3 ≤ 1
    · have hb3eq' : D'.factorization 3 = 1 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have hb3eqD : D.factorization 3 = 1 := by
        rw [hexpD 3 (haqD 3 (by decide))]
        exact hb3eq'
      have htD : (((61440 : ℚ) / 33649) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 7 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 7
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 19
            rw [hexpD 19 (haqD 19 (by decide))]
            exact hf19
          · show (1 : ℕ) ≤ D.factorization 23
            rw [hexpD 23 (haqD 23 (by decide))]
            exact hf23)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 7 ({3, 11, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 7 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((61440 : ℚ) / 33649) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 7 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 7} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3, 7} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
          · show e.factorization 7 ≤ w20Kappa 17 ({3, 7} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 7 ≤ D.factorization 7 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 7
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({3, 7} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 ({3, 7} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 17 ({3, 7} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 17 ({3, 7} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((61440 : ℚ) / 33649) - w20Fprod (insert 7 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 7} : Finset ℕ)))) ≤
          ∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((61440 : ℚ) / 33649) - w20Fprod (insert 7 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 7} : Finset ℕ)))) ≤ (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((61440 : ℚ) / 33649) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bqd_0118
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((61440 : ℝ) / 33649) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((61440 : ℚ) / 33649) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((61440 : ℝ) / 33649))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((61440 : ℝ) / 33649)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((61440 : ℝ) / 33649)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((61440 : ℚ) / 33649) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((66560 : ℚ) / 33649) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 7 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 7
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 19
            rw [hexpD 19 (haqD 19 (by decide))]
            exact hf19
          · show (1 : ℕ) ≤ D.factorization 23
            rw [hexpD 23 (haqD 23 (by decide))]
            exact hf23)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 7 ({3, 11, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 7 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((66560 : ℚ) / 33649) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 7 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({7} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
          · show e.factorization 7 ≤ w20Kappa 17 ({7} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 7 ≤ D.factorization 7 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 7
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({7} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 ({7} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 17 ({7} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 17 ({7} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((66560 : ℚ) / 33649) - w20Fprod (insert 7 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)))) ≤
          ∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((66560 : ℚ) / 33649) - w20Fprod (insert 7 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)))) ≤ (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((66560 : ℚ) / 33649) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bqd_0119
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((66560 : ℝ) / 33649) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((66560 : ℚ) / 33649) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((66560 : ℝ) / 33649))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((66560 : ℝ) / 33649)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((66560 : ℝ) / 33649)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((66560 : ℚ) / 33649) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
  · by_cases hb3 : D.factorization 3 ≤ 1
    · have hb3eq' : D'.factorization 3 = 1 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have hb3eqD : D.factorization 3 = 1 := by
        rw [hexpD 3 (haqD 3 (by decide))]
        exact hb3eq'
      have htD : (((107520 : ℚ) / 62491) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 13 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 13
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 19
            rw [hexpD 19 (haqD 19 (by decide))]
            exact hf19
          · show (1 : ℕ) ≤ D.factorization 23
            rw [hexpD 23 (haqD 23 (by decide))]
            exact hf23)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 13 ({3, 11, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 13 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((107520 : ℚ) / 62491) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 13 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 13} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3, 13} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
          · show e.factorization 13 ≤ w20Kappa 17 ({3, 13} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 13 ≤ D.factorization 13 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 13
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({3, 13} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 ({3, 13} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 17 ({3, 13} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 17 ({3, 13} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((107520 : ℚ) / 62491) - w20Fprod (insert 13 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 13} : Finset ℕ)))) ≤
          ∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((107520 : ℚ) / 62491) - w20Fprod (insert 13 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 13} : Finset ℕ)))) ≤ (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((107520 : ℚ) / 62491) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bqd_0120
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((107520 : ℝ) / 62491) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((107520 : ℚ) / 62491) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((107520 : ℝ) / 62491))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((107520 : ℝ) / 62491)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((107520 : ℝ) / 62491)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((107520 : ℚ) / 62491) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((8960 : ℚ) / 4807) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 13 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 13
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 19
            rw [hexpD 19 (haqD 19 (by decide))]
            exact hf19
          · show (1 : ℕ) ≤ D.factorization 23
            rw [hexpD 23 (haqD 23 (by decide))]
            exact hf23)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 13 ({3, 11, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 13 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((8960 : ℚ) / 4807) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 13 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({13} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
          · show e.factorization 13 ≤ w20Kappa 17 ({13} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 13 ≤ D.factorization 13 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 13
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({13} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 ({13} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 17 ({13} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 17 ({13} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((8960 : ℚ) / 4807) - w20Fprod (insert 13 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)))) ≤
          ∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((8960 : ℚ) / 4807) - w20Fprod (insert 13 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)))) ≤ (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((8960 : ℚ) / 4807) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bqd_0121
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((8960 : ℝ) / 4807) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((8960 : ℚ) / 4807) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((8960 : ℝ) / 4807))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((8960 : ℝ) / 4807)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((8960 : ℝ) / 4807)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((8960 : ℚ) / 4807) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
  · by_cases hb3 : D.factorization 3 ≤ 1
    · have hb3eq' : D'.factorization 3 = 1 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have hb3eqD : D.factorization 3 = 1 := by
        rw [hexpD 3 (haqD 3 (by decide))]
        exact hb3eq'
      have htD : (((230400 : ℚ) / 139403) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 29 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 29
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 19
            rw [hexpD 19 (haqD 19 (by decide))]
            exact hf19
          · show (1 : ℕ) ≤ D.factorization 23
            rw [hexpD 23 (haqD 23 (by decide))]
            exact hf23)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 29 ({3, 11, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 29 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((230400 : ℚ) / 139403) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 29 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3, 29} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
          · show e.factorization 29 ≤ w20Kappa 17 ({3, 29} : Finset ℕ) 29
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 29 ≤ D.factorization 29 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 29
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({3, 29} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 ({3, 29} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 17 ({3, 29} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 17 ({3, 29} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((230400 : ℚ) / 139403) - w20Fprod (insert 29 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)))) ≤
          ∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((230400 : ℚ) / 139403) - w20Fprod (insert 29 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)))) ≤ (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((230400 : ℚ) / 139403) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bqd_0122
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((230400 : ℝ) / 139403) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((230400 : ℚ) / 139403) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((230400 : ℝ) / 139403))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((230400 : ℝ) / 139403)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((230400 : ℝ) / 139403)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((230400 : ℚ) / 139403) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((249600 : ℚ) / 139403) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 29 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 29
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 19
            rw [hexpD 19 (haqD 19 (by decide))]
            exact hf19
          · show (1 : ℕ) ≤ D.factorization 23
            rw [hexpD 23 (haqD 23 (by decide))]
            exact hf23)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 29 ({3, 11, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 29 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((249600 : ℚ) / 139403) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 29 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({29} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
          · show e.factorization 29 ≤ w20Kappa 17 ({29} : Finset ℕ) 29
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 29 ≤ D.factorization 29 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 29
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({29} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 ({29} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 17 ({29} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 17 ({29} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((249600 : ℚ) / 139403) - w20Fprod (insert 29 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)))) ≤
          ∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((249600 : ℚ) / 139403) - w20Fprod (insert 29 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)))) ≤ (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((249600 : ℚ) / 139403) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bqd_0123
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((249600 : ℝ) / 139403) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((249600 : ℚ) / 139403) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((249600 : ℝ) / 139403))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((249600 : ℝ) / 139403)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((249600 : ℝ) / 139403)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((249600 : ℚ) / 139403) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]




open Finset

set_option maxHeartbeats 6400000 in
theorem w19gapB_qd_28 {M q D D' : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaB M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({3, 17, 19, 23} : Finset ℕ)) (hqmem : q ∈ w12QsB) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hD'0 : D' ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hDeq
    exact hDne hDeq
  have hD'pos : 0 < D' := Nat.pos_of_ne_zero hD'0
  have hD'dvdM : D' ∣ M := by
    have h1 : q * D' ∣ q * M := by
      have htmp := hDdvdMq
      rw [hDeq, mul_comm M q] at htmp
      exact htmp
    exact Nat.dvd_of_mul_dvd_mul_left hq.pos h1
  have hqD' : ¬ q ∣ D' := fun h => hqnM (dvd_trans h hD'dvdM)
  have hdvdD2D : D' ∣ D := ⟨q, by rw [hDeq]; ring⟩
  have hdvdq : q ∣ D := ⟨D', hDeq⟩
  have hsuppD : D.primeFactors = insert q ({3, 17, 19, 23} : Finset ℕ) := by
    rw [w20_suppD_qd hq hDeq hD'0 hDne, hS']
  have hbq : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ p : ℕ, p ≠ q → D.factorization p = D'.factorization p := by
    intro p hpq
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hpq h.symm), zero_add]
  have hqPV : q ∉ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsB] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hsubD' : D'.primeFactors ⊆ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    have h := Nat.primeFactors_mono hD'dvdM hMne
    rwa [w20_betaB_supp hβ hpmax hModd hM0] at h
  have hR0val : (11 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((11 : ℕ)).primeFactors = ({11} : Finset ℕ) := by rw [Nat.Prime.primeFactors (show Nat.Prime 11 by norm_num)]
  have hDivList : {1, 11} ⊆ ((11 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (11 : ℕ) ∣ M / D' := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hD'dvdM) (Nat.pos_of_ne_zero hD'0)).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hD'dvdM]
    show ((11 : ℕ)).factorization p ≤ M.factorization p - D'.factorization p
    by_cases hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((11 : ℕ)).factorization 3 = 0 := by rw [Nat.Prime.factorization (show Nat.Prime 11 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((11 : ℕ)).factorization 11 = 1 := by rw [Nat.Prime.factorization (show Nat.Prime 11 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 11 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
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
    rw [hsuppD] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl <;> rcases h2 with h | h | h | h | h <;> first | (subst h; simp at hqPV) | norm_num at h
  have hR0dvdMq : (11 : ℕ) ∣ (M * q) / D := by
    have hdiv : (M * q) / D = M / D' := by
      rw [hDeq, mul_comm M q, Nat.mul_div_mul_left _ _ hq.pos]
    rw [hdiv]
    exact hR0dvd
  have hf3 : 1 ≤ D'.factorization 3 := by
    have hmem : 3 ∈ D'.primeFactors := by rw [hS']; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd3 : 3 ∣ D' := by
    have h1 : (3 : ℕ) ^ 1 ∣ D' := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hD'0).mpr hf3
    simpa using h1
  have hdvdD3 : 3 ∣ D := dvd_trans hdvd3 hdvdD2D
  have hf17 : 1 ≤ D'.factorization 17 := by
    have hmem : 17 ∈ D'.primeFactors := by rw [hS']; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd17 : 17 ∣ D' := by
    have h1 : (17 : ℕ) ^ 1 ∣ D' := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hD'0).mpr hf17
    simpa using h1
  have hdvdD17 : 17 ∣ D := dvd_trans hdvd17 hdvdD2D
  have hf19 : 1 ≤ D'.factorization 19 := by
    have hmem : 19 ∈ D'.primeFactors := by rw [hS']; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd19 : 19 ∣ D' := by
    have h1 : (19 : ℕ) ^ 1 ∣ D' := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hD'0).mpr hf19
    simpa using h1
  have hdvdD19 : 19 ∣ D := dvd_trans hdvd19 hdvdD2D
  have hf23 : 1 ≤ D'.factorization 23 := by
    have hmem : 23 ∈ D'.primeFactors := by rw [hS']; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd23 : 23 ∣ D' := by
    have h1 : (23 : ℕ) ^ 1 ∣ D' := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hD'0).mpr hf23
    simpa using h1
  have hdvdD23 : 23 ∣ D := dvd_trans hdvd23 hdvdD2D
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  have hpart : ∀ c : ℕ, (∑ e ∈ D.divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
      (∑ e ∈ D.divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) = I D :=
    fun c => w20_sum_inv_split hD0 c
  have hfamQD : (D : ℚ) * (∑ s ∈ ((11 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi (M * q) (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := (M * q)) (D := D) (R0 := (11 : ℕ)) (X := D) (mul_ne_zero hMne hq.ne_zero) hDne hDdvdMq hR0dvdMq (by norm_num) hdisj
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
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl
  · by_cases hb3 : D.factorization 3 ≤ 1
    · have hb3eq' : D'.factorization 3 = 1 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have hb3eqD : D.factorization 3 = 1 := by
        rw [hexpD 3 (haqD 3 (by decide))]
        exact hb3eq'
      have htD : (((13824 : ℚ) / 7429) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 5 then 1 else (if p = 3 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 5
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17
          · show (1 : ℕ) ≤ D.factorization 19
            rw [hexpD 19 (haqD 19 (by decide))]
            exact hf19
          · show (1 : ℕ) ≤ D.factorization 23
            rw [hexpD 23 (haqD 23 (by decide))]
            exact hf23)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 5 ({3, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 5 then 1 else (if p = 3 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((13824 : ℚ) / 7429) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 5 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3, 5} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
          · show e.factorization 5 ≤ w20Kappa 11 ({3, 5} : Finset ℕ) 5
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 5 ≤ D.factorization 5 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 5
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({3, 5} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({3, 5} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 11 ({3, 5} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 11 ({3, 5} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((13824 : ℚ) / 7429) - w20Fprod (insert 5 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)))) ≤
          ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((13824 : ℚ) / 7429) - w20Fprod (insert 5 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)))) ≤ (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((13824 : ℚ) / 7429) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bqd_0124
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((13824 : ℝ) / 7429) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((13824 : ℚ) / 7429) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((13824 : ℝ) / 7429))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((13824 : ℝ) / 7429)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((13824 : ℝ) / 7429)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((13824 : ℚ) / 7429) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((14976 : ℚ) / 7429) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 5 then 1 else (if p = 3 then 2 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 5
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17
          · show (1 : ℕ) ≤ D.factorization 19
            rw [hexpD 19 (haqD 19 (by decide))]
            exact hf19
          · show (1 : ℕ) ≤ D.factorization 23
            rw [hexpD 23 (haqD 23 (by decide))]
            exact hf23)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 5 ({3, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 5 then 1 else (if p = 3 then 2 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((14976 : ℚ) / 7429) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      exfalso
      have h2 : (2 : ℚ) ≤ (((14976 : ℚ) / 7429) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
  · by_cases hb3 : D.factorization 3 ≤ 1
    · have hb3eq' : D'.factorization 3 = 1 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have hb3eqD : D.factorization 3 = 1 := by
        rw [hexpD 3 (haqD 3 (by decide))]
        exact hb3eq'
      have htD : (((92160 : ℚ) / 52003) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 7 then 1 else (if p = 3 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 7
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17
          · show (1 : ℕ) ≤ D.factorization 19
            rw [hexpD 19 (haqD 19 (by decide))]
            exact hf19
          · show (1 : ℕ) ≤ D.factorization 23
            rw [hexpD 23 (haqD 23 (by decide))]
            exact hf23)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 7 ({3, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 7 then 1 else (if p = 3 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((92160 : ℚ) / 52003) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 7 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 7} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3, 7} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
          · show e.factorization 7 ≤ w20Kappa 11 ({3, 7} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 7 ≤ D.factorization 7 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 7
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({3, 7} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({3, 7} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 11 ({3, 7} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 11 ({3, 7} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((92160 : ℚ) / 52003) - w20Fprod (insert 7 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 7} : Finset ℕ)))) ≤
          ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((92160 : ℚ) / 52003) - w20Fprod (insert 7 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 7} : Finset ℕ)))) ≤ (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((92160 : ℚ) / 52003) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bqd_0125
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((92160 : ℝ) / 52003) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((92160 : ℚ) / 52003) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((92160 : ℝ) / 52003))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((92160 : ℝ) / 52003)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((92160 : ℝ) / 52003)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((92160 : ℚ) / 52003) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((99840 : ℚ) / 52003) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 7 then 1 else (if p = 3 then 2 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 7
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17
          · show (1 : ℕ) ≤ D.factorization 19
            rw [hexpD 19 (haqD 19 (by decide))]
            exact hf19
          · show (1 : ℕ) ≤ D.factorization 23
            rw [hexpD 23 (haqD 23 (by decide))]
            exact hf23)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 7 ({3, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 7 then 1 else (if p = 3 then 2 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((99840 : ℚ) / 52003) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 7 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({7} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
          · show e.factorization 7 ≤ w20Kappa 11 ({7} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 7 ≤ D.factorization 7 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 7
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({7} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({7} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 11 ({7} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 11 ({7} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((99840 : ℚ) / 52003) - w20Fprod (insert 7 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)))) ≤
          ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((99840 : ℚ) / 52003) - w20Fprod (insert 7 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)))) ≤ (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((99840 : ℚ) / 52003) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bqd_0126
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((99840 : ℝ) / 52003) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((99840 : ℚ) / 52003) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((99840 : ℝ) / 52003))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((99840 : ℝ) / 52003)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((99840 : ℝ) / 52003)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((99840 : ℚ) / 52003) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
  · by_cases hb3 : D.factorization 3 ≤ 1
    · have hb3eq' : D'.factorization 3 = 1 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have hb3eqD : D.factorization 3 = 1 := by
        rw [hexpD 3 (haqD 3 (by decide))]
        exact hb3eq'
      have htD : (((161280 : ℚ) / 96577) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 13 then 1 else (if p = 3 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 13
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17
          · show (1 : ℕ) ≤ D.factorization 19
            rw [hexpD 19 (haqD 19 (by decide))]
            exact hf19
          · show (1 : ℕ) ≤ D.factorization 23
            rw [hexpD 23 (haqD 23 (by decide))]
            exact hf23)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 13 ({3, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 13 then 1 else (if p = 3 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((161280 : ℚ) / 96577) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 13 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 13} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3, 13} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
          · show e.factorization 13 ≤ w20Kappa 11 ({3, 13} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 13 ≤ D.factorization 13 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 13
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({3, 13} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({3, 13} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 11 ({3, 13} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 11 ({3, 13} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((161280 : ℚ) / 96577) - w20Fprod (insert 13 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 13} : Finset ℕ)))) ≤
          ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((161280 : ℚ) / 96577) - w20Fprod (insert 13 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 13} : Finset ℕ)))) ≤ (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((161280 : ℚ) / 96577) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bqd_0127
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((161280 : ℝ) / 96577) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((161280 : ℚ) / 96577) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((161280 : ℝ) / 96577))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((161280 : ℝ) / 96577)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((161280 : ℝ) / 96577)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((161280 : ℚ) / 96577) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((13440 : ℚ) / 7429) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 13 then 1 else (if p = 3 then 2 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 13
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17
          · show (1 : ℕ) ≤ D.factorization 19
            rw [hexpD 19 (haqD 19 (by decide))]
            exact hf19
          · show (1 : ℕ) ≤ D.factorization 23
            rw [hexpD 23 (haqD 23 (by decide))]
            exact hf23)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 13 ({3, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 13 then 1 else (if p = 3 then 2 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((13440 : ℚ) / 7429) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 13 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({13} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
          · show e.factorization 13 ≤ w20Kappa 11 ({13} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 13 ≤ D.factorization 13 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 13
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({13} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({13} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 11 ({13} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 11 ({13} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((13440 : ℚ) / 7429) - w20Fprod (insert 13 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)))) ≤
          ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((13440 : ℚ) / 7429) - w20Fprod (insert 13 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)))) ≤ (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((13440 : ℚ) / 7429) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bqd_0128
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((13440 : ℝ) / 7429) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((13440 : ℚ) / 7429) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((13440 : ℝ) / 7429))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((13440 : ℝ) / 7429)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((13440 : ℝ) / 7429)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((13440 : ℚ) / 7429) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
  · by_cases hb3 : D.factorization 3 ≤ 1
    · have hb3eq' : D'.factorization 3 = 1 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have hb3eqD : D.factorization 3 = 1 := by
        rw [hexpD 3 (haqD 3 (by decide))]
        exact hb3eq'
      have htD : (((345600 : ℚ) / 215441) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 29 then 1 else (if p = 3 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 29
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17
          · show (1 : ℕ) ≤ D.factorization 19
            rw [hexpD 19 (haqD 19 (by decide))]
            exact hf19
          · show (1 : ℕ) ≤ D.factorization 23
            rw [hexpD 23 (haqD 23 (by decide))]
            exact hf23)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 29 ({3, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 29 then 1 else (if p = 3 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((345600 : ℚ) / 215441) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 29 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3, 29} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
          · show e.factorization 29 ≤ w20Kappa 11 ({3, 29} : Finset ℕ) 29
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 29 ≤ D.factorization 29 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 29
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({3, 29} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({3, 29} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 11 ({3, 29} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 11 ({3, 29} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((345600 : ℚ) / 215441) - w20Fprod (insert 29 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)))) ≤
          ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((345600 : ℚ) / 215441) - w20Fprod (insert 29 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)))) ≤ (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((345600 : ℚ) / 215441) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bqd_0129
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((345600 : ℝ) / 215441) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((345600 : ℚ) / 215441) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((345600 : ℝ) / 215441))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((345600 : ℝ) / 215441)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((345600 : ℝ) / 215441)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((345600 : ℚ) / 215441) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((374400 : ℚ) / 215441) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 29 then 1 else (if p = 3 then 2 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 29
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17
          · show (1 : ℕ) ≤ D.factorization 19
            rw [hexpD 19 (haqD 19 (by decide))]
            exact hf19
          · show (1 : ℕ) ≤ D.factorization 23
            rw [hexpD 23 (haqD 23 (by decide))]
            exact hf23)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 29 ({3, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 29 then 1 else (if p = 3 then 2 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((374400 : ℚ) / 215441) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 29 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({29} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
          · show e.factorization 29 ≤ w20Kappa 11 ({29} : Finset ℕ) 29
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 29 ≤ D.factorization 29 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 29
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({29} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({29} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 11 ({29} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 23 ≤ w20Kappa 11 ({29} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((374400 : ℚ) / 215441) - w20Fprod (insert 29 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)))) ≤
          ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((374400 : ℚ) / 215441) - w20Fprod (insert 29 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)))) ≤ (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((374400 : ℚ) / 215441) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bqd_0130
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((374400 : ℝ) / 215441) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((374400 : ℚ) / 215441) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((374400 : ℝ) / 215441))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((374400 : ℝ) / 215441)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((374400 : ℝ) / 215441)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((374400 : ℚ) / 215441) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]

set_option maxHeartbeats 6400000 in
theorem w19gapB_qd_29 {M q D D' : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaB M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({11, 17, 19, 23} : Finset ℕ)) (hqmem : q ∈ w12QsB) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hD'0 : D' ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hDeq
    exact hDne hDeq
  have hD'pos : 0 < D' := Nat.pos_of_ne_zero hD'0
  have hD'dvdM : D' ∣ M := by
    have h1 : q * D' ∣ q * M := by
      have htmp := hDdvdMq
      rw [hDeq, mul_comm M q] at htmp
      exact htmp
    exact Nat.dvd_of_mul_dvd_mul_left hq.pos h1
  have hqD' : ¬ q ∣ D' := fun h => hqnM (dvd_trans h hD'dvdM)
  have hdvdD2D : D' ∣ D := ⟨q, by rw [hDeq]; ring⟩
  have hdvdq : q ∣ D := ⟨D', hDeq⟩
  have hsuppD : D.primeFactors = insert q ({11, 17, 19, 23} : Finset ℕ) := by
    rw [w20_suppD_qd hq hDeq hD'0 hDne, hS']
  have hbq : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ p : ℕ, p ≠ q → D.factorization p = D'.factorization p := by
    intro p hpq
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hpq h.symm), zero_add]
  have hqPV : q ∉ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsB] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hsubD' : D'.primeFactors ⊆ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    have h := Nat.primeFactors_mono hD'dvdM hMne
    rwa [w20_betaB_supp hβ hpmax hModd hM0] at h
  have hR0val : (3 * 3 * 3 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((3 * 3 * 3 : ℕ)).primeFactors = ({3} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 3 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 3, 9, 27} ⊆ ((3 * 3 * 3 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (3 * 3 * 3 : ℕ) ∣ M / D' := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hD'dvdM) (Nat.pos_of_ne_zero hD'0)).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hD'dvdM]
    show ((3 * 3 * 3 : ℕ)).factorization p ≤ M.factorization p - D'.factorization p
    by_cases hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((3 * 3 * 3 : ℕ)).factorization 3 = 3 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 3 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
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
    rw [hsuppD] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl <;> rcases h2 with h | h | h | h | h <;> first | (subst h; simp at hqPV) | norm_num at h
  have hR0dvdMq : (3 * 3 * 3 : ℕ) ∣ (M * q) / D := by
    have hdiv : (M * q) / D = M / D' := by
      rw [hDeq, mul_comm M q, Nat.mul_div_mul_left _ _ hq.pos]
    rw [hdiv]
    exact hR0dvd
  have hf11 : 1 ≤ D'.factorization 11 := by
    have hmem : 11 ∈ D'.primeFactors := by rw [hS']; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd11 : 11 ∣ D' := by
    have h1 : (11 : ℕ) ^ 1 ∣ D' := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hD'0).mpr hf11
    simpa using h1
  have hdvdD11 : 11 ∣ D := dvd_trans hdvd11 hdvdD2D
  have hf17 : 1 ≤ D'.factorization 17 := by
    have hmem : 17 ∈ D'.primeFactors := by rw [hS']; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd17 : 17 ∣ D' := by
    have h1 : (17 : ℕ) ^ 1 ∣ D' := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hD'0).mpr hf17
    simpa using h1
  have hdvdD17 : 17 ∣ D := dvd_trans hdvd17 hdvdD2D
  have hf19 : 1 ≤ D'.factorization 19 := by
    have hmem : 19 ∈ D'.primeFactors := by rw [hS']; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd19 : 19 ∣ D' := by
    have h1 : (19 : ℕ) ^ 1 ∣ D' := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hD'0).mpr hf19
    simpa using h1
  have hdvdD19 : 19 ∣ D := dvd_trans hdvd19 hdvdD2D
  have hf23 : 1 ≤ D'.factorization 23 := by
    have hmem : 23 ∈ D'.primeFactors := by rw [hS']; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd23 : 23 ∣ D' := by
    have h1 : (23 : ℕ) ^ 1 ∣ D' := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hD'0).mpr hf23
    simpa using h1
  have hdvdD23 : 23 ∣ D := dvd_trans hdvd23 hdvdD2D
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  have hpart : ∀ c : ℕ, (∑ e ∈ D.divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
      (∑ e ∈ D.divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) = I D :=
    fun c => w20_sum_inv_split hD0 c
  have hfamQD : (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi (M * q) (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := (M * q)) (D := D) (R0 := (3 * 3 * 3 : ℕ)) (X := D) (mul_ne_zero hMne hq.ne_zero) hDne hDdvdMq hR0dvdMq (by norm_num) hdisj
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
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl
  · have htD : (((124416 : ℚ) / 81719) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 5 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 5
          exact le_of_eq hbq.symm
        · show (1 : ℕ) ≤ D.factorization 11
          rw [hexpD 11 (haqD 11 (by decide))]
          exact hf11
        · show (1 : ℕ) ≤ D.factorization 17
          rw [hexpD 17 (haqD 17 (by decide))]
          exact hf17
        · show (1 : ℕ) ≤ D.factorization 19
          rw [hexpD 19 (haqD 19 (by decide))]
          exact hf19
        · show (1 : ℕ) ≤ D.factorization 23
          rw [hexpD 23 (haqD 23 (by decide))]
          exact hf23)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 5 ({11, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 5 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((124416 : ℚ) / 81719) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hBle1 : ∀ s ∈ ({3, 9} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 5 ({11, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := ({5} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 5 ≤ w20Kappa 3 ({5} : Finset ℕ) 5
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 5 ≤ D.factorization 5 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 5
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 3 ({5} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 ({5} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 3 ({5} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 3 ({5} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := ({5} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 5 ≤ w20Kappa 9 ({5} : Finset ℕ) 5
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 5 ≤ D.factorization 5 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 5
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 9 ({5} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 9 ({5} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 9 ({5} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 9 ({5} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (((124416 : ℚ) / 81719) - w20Fprod (insert 5 ({11, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, htD]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (((124416 : ℚ) / 81719) - w20Fprod (insert 5 ({11, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)))) ≤ (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfamQD]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((124416 : ℚ) / 81719) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bqd_0131
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      linarith [hmul, hD1]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((124416 : ℝ) / 81719) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((124416 : ℚ) / 81719) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((124416 : ℝ) / 81719))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((124416 : ℝ) / 81719)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((124416 : ℝ) / 81719)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((124416 : ℚ) / 81719) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have htD : (((829440 : ℚ) / 572033) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 7 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 7
          exact le_of_eq hbq.symm
        · show (1 : ℕ) ≤ D.factorization 11
          rw [hexpD 11 (haqD 11 (by decide))]
          exact hf11
        · show (1 : ℕ) ≤ D.factorization 17
          rw [hexpD 17 (haqD 17 (by decide))]
          exact hf17
        · show (1 : ℕ) ≤ D.factorization 19
          rw [hexpD 19 (haqD 19 (by decide))]
          exact hf19
        · show (1 : ℕ) ≤ D.factorization 23
          rw [hexpD 23 (haqD 23 (by decide))]
          exact hf23)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 7 ({11, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 7 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((829440 : ℚ) / 572033) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hBle1 : ∀ s ∈ ({3, 9} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 7 ({11, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := ({7} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 ({7} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 7 ≤ D.factorization 7 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 7
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 3 ({7} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 ({7} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 3 ({7} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 3 ({7} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := ({7} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 9 ({7} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 7 ≤ D.factorization 7 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 7
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 9 ({7} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 9 ({7} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 9 ({7} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 9 ({7} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (((829440 : ℚ) / 572033) - w20Fprod (insert 7 ({11, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, htD]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (((829440 : ℚ) / 572033) - w20Fprod (insert 7 ({11, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)))) ≤ (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfamQD]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((829440 : ℚ) / 572033) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bqd_0132
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      linarith [hmul, hD1]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((829440 : ℝ) / 572033) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((829440 : ℚ) / 572033) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((829440 : ℝ) / 572033))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((829440 : ℝ) / 572033)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((829440 : ℝ) / 572033)) + 1 / 1000) ≤
        (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((829440 : ℚ) / 572033) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have htD : (((1451520 : ℚ) / 1062347) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 13 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 13
          exact le_of_eq hbq.symm
        · show (1 : ℕ) ≤ D.factorization 11
          rw [hexpD 11 (haqD 11 (by decide))]
          exact hf11
        · show (1 : ℕ) ≤ D.factorization 17
          rw [hexpD 17 (haqD 17 (by decide))]
          exact hf17
        · show (1 : ℕ) ≤ D.factorization 19
          rw [hexpD 19 (haqD 19 (by decide))]
          exact hf19
        · show (1 : ℕ) ≤ D.factorization 23
          rw [hexpD 23 (haqD 23 (by decide))]
          exact hf23)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 13 ({11, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 13 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((1451520 : ℚ) / 1062347) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hBle1 : ∀ s ∈ ({3, 9} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 13 ({11, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := ({13} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 3 ({13} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 13 ≤ D.factorization 13 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 13
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 3 ({13} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 ({13} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 3 ({13} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 3 ({13} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := ({13} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 9 ({13} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 13 ≤ D.factorization 13 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 13
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 9 ({13} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 9 ({13} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 9 ({13} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 9 ({13} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (((1451520 : ℚ) / 1062347) - w20Fprod (insert 13 ({11, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, htD]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (((1451520 : ℚ) / 1062347) - w20Fprod (insert 13 ({11, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)))) ≤ (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfamQD]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1451520 : ℚ) / 1062347) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bqd_0133
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      linarith [hmul, hD1]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((1451520 : ℝ) / 1062347) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((1451520 : ℚ) / 1062347) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1451520 : ℝ) / 1062347))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((1451520 : ℝ) / 1062347)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1451520 : ℝ) / 1062347)) + 1 / 1000) ≤
        (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1451520 : ℚ) / 1062347) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have htD : (((3110400 : ℚ) / 2369851) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 29 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 29
          exact le_of_eq hbq.symm
        · show (1 : ℕ) ≤ D.factorization 11
          rw [hexpD 11 (haqD 11 (by decide))]
          exact hf11
        · show (1 : ℕ) ≤ D.factorization 17
          rw [hexpD 17 (haqD 17 (by decide))]
          exact hf17
        · show (1 : ℕ) ≤ D.factorization 19
          rw [hexpD 19 (haqD 19 (by decide))]
          exact hf19
        · show (1 : ℕ) ≤ D.factorization 23
          rw [hexpD 23 (haqD 23 (by decide))]
          exact hf23)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 29 ({11, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 29 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((3110400 : ℚ) / 2369851) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hBle1 : ∀ s ∈ ({3, 9, 27} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 29 ({11, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := ({29} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 29 ≤ w20Kappa 3 ({29} : Finset ℕ) 29
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 29 ≤ D.factorization 29 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 29
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 3 ({29} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 ({29} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 3 ({29} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 3 ({29} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := ({29} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 29 ≤ w20Kappa 9 ({29} : Finset ℕ) 29
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 29 ≤ D.factorization 29 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 29
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 9 ({29} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 9 ({29} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 9 ({29} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 9 ({29} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 27) (C := ({29} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 29 ≤ w20Kappa 27 ({29} : Finset ℕ) 29
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 29 ≤ D.factorization 29 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 29
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 27 ({29} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 27 ({29} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 27 ({29} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 27 ({29} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9, 27} : Finset ℕ), (s : ℚ) * (((3110400 : ℚ) / 2369851) - w20Fprod (insert 29 ({11, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 27} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, htD]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 27} : Finset ℕ), (s : ℚ) * (((3110400 : ℚ) / 2369851) - w20Fprod (insert 29 ({11, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)))) ≤ (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 27} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfamQD]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((3110400 : ℚ) / 2369851) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bqd_0134
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      linarith [hmul, hD1]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((3110400 : ℝ) / 2369851) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((3110400 : ℚ) / 2369851) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((3110400 : ℝ) / 2369851))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((3110400 : ℝ) / 2369851)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((3110400 : ℝ) / 2369851)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((3110400 : ℚ) / 2369851) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]

end Erdos470
