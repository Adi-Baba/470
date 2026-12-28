import Erdos470.StepCost53h0
import Erdos470.StepCost53h2
import Mathlib.Tactic

namespace Erdos470





open Finset

set_option maxHeartbeats 6400000 in
theorem w19gapA_qd_16 {M q D D' : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({3, 7, 13} : Finset ℕ)) (hqmem : q ∈ w12QsA) :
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
  have hsuppD : D.primeFactors = insert q ({3, 7, 13} : Finset ℕ) := by
    rw [w20_suppD_qd hq hDeq hD'0 hDne, hS']
  have hbq : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ p : ℕ, p ≠ q → D.factorization p = D'.factorization p := by
    intro p hpq
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hpq h.symm), zero_add]
  have hqPV : q ∉ ({3, 7, 11, 13, 17} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsA] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 7, 11, 13, 17} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hsubD' : D'.primeFactors ⊆ ({3, 7, 11, 13, 17} : Finset ℕ) := by
    have h := Nat.primeFactors_mono hD'dvdM hMne
    rwa [w20_betaA_supp hβ hpmax hModd hM0] at h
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
        have h2 : D'.factorization 11 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
        have h3 : 1 ≤ M.factorization 11 := (w20_betaA_min11 hβ)
        omega
      · have h1 : ((11 * 17 : ℕ)).factorization 13 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((11 * 17 : ℕ)).factorization 17 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 17 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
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
  have hf7 : 1 ≤ D'.factorization 7 := by
    have hmem : 7 ∈ D'.primeFactors := by rw [hS']; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd7 : 7 ∣ D' := by
    have h1 : (7 : ℕ) ^ 1 ∣ D' := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hD'0).mpr hf7
    simpa using h1
  have hdvdD7 : 7 ∣ D := dvd_trans hdvd7 hdvdD2D
  have hf13 : 1 ≤ D'.factorization 13 := by
    have hmem : 13 ∈ D'.primeFactors := by rw [hS']; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd13 : 13 ∣ D' := by
    have h1 : (13 : ℕ) ^ 1 ∣ D' := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hD'0).mpr hf13
    simpa using h1
  have hdvdD13 : 13 ∣ D := dvd_trans hdvd13 hdvdD2D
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
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · by_cases hb3 : D.factorization 3 ≤ 1
    · have hb3eq' : D'.factorization 3 = 1 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have hb3eqD : D.factorization 3 = 1 := by
        rw [hexpD 3 (haqD 3 (by decide))]
        exact hb3eq'
      have htD : (((128 : ℚ) / 65) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 5 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 5
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 5 ({3, 7, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 5 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((128 : ℚ) / 65) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 5 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)) := by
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
          · show e.factorization 7 ≤ w20Kappa 11 ({3, 5} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 ({3, 5} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 65) - w20Fprod (insert 5 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)))) ≤
          ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 65) - w20Fprod (insert 5 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)))) ≤ (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((128 : ℚ) / 65) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0166
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((128 : ℝ) / 65) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((128 : ℚ) / 65) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((128 : ℝ) / 65))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((128 : ℝ) / 65)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((128 : ℝ) / 65)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((128 : ℚ) / 65) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((32 : ℚ) / 15) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 5 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 5
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 5 ({3, 7, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 5 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((32 : ℚ) / 15) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      exfalso
      have h2 : (2 : ℚ) ≤ (((32 : ℚ) / 15) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
  · by_cases hb3 : D.factorization 3 ≤ 1
    · have hb3eq' : D'.factorization 3 = 1 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have hb3eqD : D.factorization 3 = 1 := by
        rw [hexpD 3 (haqD 3 (by decide))]
        exact hb3eq'
      have htD : (((1280 : ℚ) / 741) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 19 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 19
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 19 ({3, 7, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 19 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((1280 : ℚ) / 741) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 19 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({3, 19} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3, 19} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 19 ≤ w20Kappa 11 ({3, 19} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 19 ≤ D.factorization 19 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 19
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({3, 19} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({3, 19} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 ({3, 19} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3, 19} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 19 ≤ w20Kappa 17 ({3, 19} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 19 ≤ D.factorization 19 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 19
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({3, 19} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 17 ({3, 19} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({3, 19} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((1280 : ℚ) / 741) - w20Fprod (insert 19 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({3, 19} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((1280 : ℚ) / 741) - w20Fprod (insert 19 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({3, 19} : Finset ℕ)))) ≤ (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1280 : ℚ) / 741) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0167
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((1280 : ℝ) / 741) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((1280 : ℚ) / 741) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1280 : ℝ) / 741))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((1280 : ℝ) / 741)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1280 : ℝ) / 741)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1280 : ℚ) / 741) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((320 : ℚ) / 171) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 19 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 19
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 19 ({3, 7, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 19 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((320 : ℚ) / 171) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 19 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({19} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({19} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 19 ≤ w20Kappa 11 ({19} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 19 ≤ D.factorization 19 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 19
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({19} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({19} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 ({19} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({19} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 19 ≤ w20Kappa 17 ({19} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 19 ≤ D.factorization 19 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 19
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({19} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 17 ({19} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({19} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((320 : ℚ) / 171) - w20Fprod (insert 19 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({19} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((320 : ℚ) / 171) - w20Fprod (insert 19 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({19} : Finset ℕ)))) ≤ (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((320 : ℚ) / 171) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0168
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((320 : ℝ) / 171) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((320 : ℚ) / 171) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((320 : ℝ) / 171))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((320 : ℝ) / 171)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((320 : ℝ) / 171)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((320 : ℚ) / 171) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have htD : (((512 : ℚ) / 299) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 23 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 23
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 23 ({3, 7, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 23 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((512 : ℚ) / 299) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 23 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({3, 23} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3, 23} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 23 ≤ w20Kappa 11 ({3, 23} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 23 ≤ D.factorization 23 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 23
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({3, 23} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({3, 23} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 ({3, 23} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3, 23} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 23 ≤ w20Kappa 17 ({3, 23} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 23 ≤ D.factorization 23 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 23
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({3, 23} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 17 ({3, 23} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({3, 23} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((512 : ℚ) / 299) - w20Fprod (insert 23 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({3, 23} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((512 : ℚ) / 299) - w20Fprod (insert 23 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({3, 23} : Finset ℕ)))) ≤ (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((512 : ℚ) / 299) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0169
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((512 : ℝ) / 299) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((512 : ℚ) / 299) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((512 : ℝ) / 299))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((512 : ℝ) / 299)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((512 : ℝ) / 299)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((512 : ℚ) / 299) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((128 : ℚ) / 69) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 23 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 23
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 23 ({3, 7, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 23 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((128 : ℚ) / 69) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 23 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({23} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({23} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 23 ≤ w20Kappa 11 ({23} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 23 ≤ D.factorization 23 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 23
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({23} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({23} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 ({23} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({23} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 23 ≤ w20Kappa 17 ({23} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 23 ≤ D.factorization 23 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 23
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({23} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 17 ({23} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({23} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 69) - w20Fprod (insert 23 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({23} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 69) - w20Fprod (insert 23 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({23} : Finset ℕ)))) ≤ (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((128 : ℚ) / 69) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0170
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((128 : ℝ) / 69) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((128 : ℚ) / 69) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((128 : ℝ) / 69))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((128 : ℝ) / 69)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((128 : ℝ) / 69)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((128 : ℚ) / 69) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have htD : (((640 : ℚ) / 377) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 29 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 29
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 29 ({3, 7, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 29 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((640 : ℚ) / 377) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 29 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)) := by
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
          · show e.factorization 7 ≤ w20Kappa 11 ({3, 29} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 ({3, 29} : Finset ℕ) 13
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
          · show e.factorization 7 ≤ w20Kappa 17 ({3, 29} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({3, 29} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((640 : ℚ) / 377) - w20Fprod (insert 29 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((640 : ℚ) / 377) - w20Fprod (insert 29 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)))) ≤ (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((640 : ℚ) / 377) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0171
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((640 : ℝ) / 377) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((640 : ℚ) / 377) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((640 : ℝ) / 377))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((640 : ℝ) / 377)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((640 : ℝ) / 377)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((640 : ℚ) / 377) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((160 : ℚ) / 87) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 29 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 29
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 29 ({3, 7, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 29 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((160 : ℚ) / 87) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 29 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) := by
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
          · show e.factorization 7 ≤ w20Kappa 11 ({29} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 ({29} : Finset ℕ) 13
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
          · show e.factorization 7 ≤ w20Kappa 17 ({29} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({29} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((160 : ℚ) / 87) - w20Fprod (insert 29 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((160 : ℚ) / 87) - w20Fprod (insert 29 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)))) ≤ (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((160 : ℚ) / 87) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0172
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((160 : ℝ) / 87) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((160 : ℚ) / 87) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((160 : ℝ) / 87))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((160 : ℝ) / 87)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((160 : ℝ) / 87)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((160 : ℚ) / 87) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have htD : (((2048 : ℚ) / 1209) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 31 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 31
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 31 ({3, 7, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 31 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((2048 : ℚ) / 1209) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 31 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({3, 31} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3, 31} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 31 ≤ w20Kappa 11 ({3, 31} : Finset ℕ) 31
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 31 ≤ D.factorization 31 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 31
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({3, 31} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({3, 31} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 ({3, 31} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3, 31} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 31 ≤ w20Kappa 17 ({3, 31} : Finset ℕ) 31
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 31 ≤ D.factorization 31 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 31
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({3, 31} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 17 ({3, 31} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({3, 31} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((2048 : ℚ) / 1209) - w20Fprod (insert 31 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({3, 31} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((2048 : ℚ) / 1209) - w20Fprod (insert 31 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({3, 31} : Finset ℕ)))) ≤ (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((2048 : ℚ) / 1209) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0173
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((2048 : ℝ) / 1209) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((2048 : ℚ) / 1209) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((2048 : ℝ) / 1209))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((2048 : ℝ) / 1209)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((2048 : ℝ) / 1209)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((2048 : ℚ) / 1209) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((512 : ℚ) / 279) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 31 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 31
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 31 ({3, 7, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 31 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((512 : ℚ) / 279) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 31 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({31} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({31} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 31 ≤ w20Kappa 11 ({31} : Finset ℕ) 31
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 31 ≤ D.factorization 31 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 31
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({31} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({31} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 ({31} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({31} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 31 ≤ w20Kappa 17 ({31} : Finset ℕ) 31
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 31 ≤ D.factorization 31 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 31
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({31} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 17 ({31} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({31} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((512 : ℚ) / 279) - w20Fprod (insert 31 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({31} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((512 : ℚ) / 279) - w20Fprod (insert 31 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({31} : Finset ℕ)))) ≤ (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((512 : ℚ) / 279) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0174
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((512 : ℝ) / 279) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((512 : ℚ) / 279) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((512 : ℝ) / 279))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((512 : ℝ) / 279)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((512 : ℝ) / 279)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((512 : ℚ) / 279) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have htD : (((2432 : ℚ) / 1443) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 37 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 37
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 37 ({3, 7, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 37 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((2432 : ℚ) / 1443) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 37 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({3, 37} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3, 37} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 37 ≤ w20Kappa 11 ({3, 37} : Finset ℕ) 37
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 37 ≤ D.factorization 37 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 37
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({3, 37} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({3, 37} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 ({3, 37} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3, 37} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 37 ≤ w20Kappa 17 ({3, 37} : Finset ℕ) 37
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 37 ≤ D.factorization 37 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 37
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({3, 37} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 17 ({3, 37} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({3, 37} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((2432 : ℚ) / 1443) - w20Fprod (insert 37 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({3, 37} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((2432 : ℚ) / 1443) - w20Fprod (insert 37 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({3, 37} : Finset ℕ)))) ≤ (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((2432 : ℚ) / 1443) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0175
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((2432 : ℝ) / 1443) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((2432 : ℚ) / 1443) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((2432 : ℝ) / 1443))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((2432 : ℝ) / 1443)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((2432 : ℝ) / 1443)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((2432 : ℚ) / 1443) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((608 : ℚ) / 333) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 37 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 37
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 37 ({3, 7, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 37 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((608 : ℚ) / 333) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 37 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({37} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({37} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 37 ≤ w20Kappa 11 ({37} : Finset ℕ) 37
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 37 ≤ D.factorization 37 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 37
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({37} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({37} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 ({37} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({37} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 37 ≤ w20Kappa 17 ({37} : Finset ℕ) 37
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 37 ≤ D.factorization 37 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 37
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({37} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 17 ({37} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({37} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((608 : ℚ) / 333) - w20Fprod (insert 37 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({37} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((608 : ℚ) / 333) - w20Fprod (insert 37 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({37} : Finset ℕ)))) ≤ (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((608 : ℚ) / 333) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0176
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((608 : ℝ) / 333) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((608 : ℚ) / 333) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((608 : ℝ) / 333))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((608 : ℝ) / 333)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((608 : ℝ) / 333)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((608 : ℚ) / 333) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have htD : (((896 : ℚ) / 533) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 41 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 41
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 41 ({3, 7, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 41 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((896 : ℚ) / 533) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 41 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({3, 41} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3, 41} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 41 ≤ w20Kappa 11 ({3, 41} : Finset ℕ) 41
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 41 ≤ D.factorization 41 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 41
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({3, 41} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({3, 41} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 ({3, 41} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3, 41} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 41 ≤ w20Kappa 17 ({3, 41} : Finset ℕ) 41
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 41 ≤ D.factorization 41 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 41
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({3, 41} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 17 ({3, 41} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({3, 41} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((896 : ℚ) / 533) - w20Fprod (insert 41 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({3, 41} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((896 : ℚ) / 533) - w20Fprod (insert 41 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({3, 41} : Finset ℕ)))) ≤ (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((896 : ℚ) / 533) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0177
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((896 : ℝ) / 533) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((896 : ℚ) / 533) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((896 : ℝ) / 533))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((896 : ℝ) / 533)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((896 : ℝ) / 533)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((896 : ℚ) / 533) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((224 : ℚ) / 123) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 41 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 41
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 41 ({3, 7, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 41 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((224 : ℚ) / 123) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 41 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({41} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({41} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 41 ≤ w20Kappa 11 ({41} : Finset ℕ) 41
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 41 ≤ D.factorization 41 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 41
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({41} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({41} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 ({41} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({41} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 41 ≤ w20Kappa 17 ({41} : Finset ℕ) 41
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 41 ≤ D.factorization 41 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 41
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({41} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 17 ({41} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({41} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 123) - w20Fprod (insert 41 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({41} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 123) - w20Fprod (insert 41 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({41} : Finset ℕ)))) ≤ (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((224 : ℚ) / 123) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0178
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((224 : ℝ) / 123) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((224 : ℚ) / 123) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((224 : ℝ) / 123))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((224 : ℝ) / 123)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((224 : ℝ) / 123)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((224 : ℚ) / 123) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have htD : (((2816 : ℚ) / 1677) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 43 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 43
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 43 ({3, 7, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 43 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((2816 : ℚ) / 1677) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 43 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({3, 43} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3, 43} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 43 ≤ w20Kappa 11 ({3, 43} : Finset ℕ) 43
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 43 ≤ D.factorization 43 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 43
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({3, 43} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({3, 43} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 ({3, 43} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3, 43} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 43 ≤ w20Kappa 17 ({3, 43} : Finset ℕ) 43
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 43 ≤ D.factorization 43 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 43
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({3, 43} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 17 ({3, 43} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({3, 43} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((2816 : ℚ) / 1677) - w20Fprod (insert 43 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({3, 43} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((2816 : ℚ) / 1677) - w20Fprod (insert 43 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({3, 43} : Finset ℕ)))) ≤ (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((2816 : ℚ) / 1677) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0179
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((2816 : ℝ) / 1677) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((2816 : ℚ) / 1677) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((2816 : ℝ) / 1677))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((2816 : ℝ) / 1677)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((2816 : ℝ) / 1677)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((2816 : ℚ) / 1677) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((704 : ℚ) / 387) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 43 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 43
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 43 ({3, 7, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 43 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((704 : ℚ) / 387) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 43 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({43} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({43} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 43 ≤ w20Kappa 11 ({43} : Finset ℕ) 43
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 43 ≤ D.factorization 43 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 43
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({43} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({43} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 ({43} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({43} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 43 ≤ w20Kappa 17 ({43} : Finset ℕ) 43
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 43 ≤ D.factorization 43 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 43
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({43} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 17 ({43} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({43} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((704 : ℚ) / 387) - w20Fprod (insert 43 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({43} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((704 : ℚ) / 387) - w20Fprod (insert 43 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({43} : Finset ℕ)))) ≤ (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((704 : ℚ) / 387) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0180
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((704 : ℝ) / 387) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((704 : ℚ) / 387) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((704 : ℝ) / 387))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((704 : ℝ) / 387)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((704 : ℝ) / 387)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((704 : ℚ) / 387) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have htD : (((1024 : ℚ) / 611) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 47 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 47
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 47 ({3, 7, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 47 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((1024 : ℚ) / 611) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 47 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({3, 47} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3, 47} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 47 ≤ w20Kappa 11 ({3, 47} : Finset ℕ) 47
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 47 ≤ D.factorization 47 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 47
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({3, 47} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({3, 47} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 ({3, 47} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3, 47} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 47 ≤ w20Kappa 17 ({3, 47} : Finset ℕ) 47
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 47 ≤ D.factorization 47 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 47
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({3, 47} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 17 ({3, 47} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({3, 47} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((1024 : ℚ) / 611) - w20Fprod (insert 47 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({3, 47} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((1024 : ℚ) / 611) - w20Fprod (insert 47 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({3, 47} : Finset ℕ)))) ≤ (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1024 : ℚ) / 611) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0181
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((1024 : ℝ) / 611) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((1024 : ℚ) / 611) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1024 : ℝ) / 611))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((1024 : ℝ) / 611)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1024 : ℝ) / 611)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1024 : ℚ) / 611) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((256 : ℚ) / 141) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 47 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 47
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 47 ({3, 7, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 47 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((256 : ℚ) / 141) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 47 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({47} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({47} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 47 ≤ w20Kappa 11 ({47} : Finset ℕ) 47
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 47 ≤ D.factorization 47 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 47
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({47} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({47} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 ({47} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({47} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 47 ≤ w20Kappa 17 ({47} : Finset ℕ) 47
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 47 ≤ D.factorization 47 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 47
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({47} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 17 ({47} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({47} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((256 : ℚ) / 141) - w20Fprod (insert 47 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({47} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((256 : ℚ) / 141) - w20Fprod (insert 47 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({47} : Finset ℕ)))) ≤ (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((256 : ℚ) / 141) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0182
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((256 : ℝ) / 141) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((256 : ℚ) / 141) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((256 : ℝ) / 141))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((256 : ℝ) / 141)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((256 : ℝ) / 141)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((256 : ℚ) / 141) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have htD : (((1152 : ℚ) / 689) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 53 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 53
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 53 ({3, 7, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 53 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((1152 : ℚ) / 689) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 53 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({3, 53} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3, 53} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 53 ≤ w20Kappa 11 ({3, 53} : Finset ℕ) 53
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 53 ≤ D.factorization 53 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 53
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({3, 53} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({3, 53} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 ({3, 53} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3, 53} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 53 ≤ w20Kappa 17 ({3, 53} : Finset ℕ) 53
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 53 ≤ D.factorization 53 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 53
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({3, 53} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 17 ({3, 53} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({3, 53} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((1152 : ℚ) / 689) - w20Fprod (insert 53 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({3, 53} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((1152 : ℚ) / 689) - w20Fprod (insert 53 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({3, 53} : Finset ℕ)))) ≤ (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1152 : ℚ) / 689) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0183
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((1152 : ℝ) / 689) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((1152 : ℚ) / 689) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1152 : ℝ) / 689))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((1152 : ℝ) / 689)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1152 : ℝ) / 689)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1152 : ℚ) / 689) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((96 : ℚ) / 53) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 53 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 53
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 53 ({3, 7, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 53 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((96 : ℚ) / 53) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 53 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({53} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({53} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 53 ≤ w20Kappa 11 ({53} : Finset ℕ) 53
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 53 ≤ D.factorization 53 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 53
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({53} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({53} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 ({53} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({53} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 53 ≤ w20Kappa 17 ({53} : Finset ℕ) 53
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 53 ≤ D.factorization 53 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 53
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({53} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 17 ({53} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({53} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((96 : ℚ) / 53) - w20Fprod (insert 53 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({53} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((96 : ℚ) / 53) - w20Fprod (insert 53 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({53} : Finset ℕ)))) ≤ (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((96 : ℚ) / 53) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0184
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((96 : ℝ) / 53) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((96 : ℚ) / 53) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((96 : ℝ) / 53))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((96 : ℝ) / 53)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((96 : ℝ) / 53)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((96 : ℚ) / 53) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have htD : (((1280 : ℚ) / 767) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 59 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 59
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 59 ({3, 7, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 59 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((1280 : ℚ) / 767) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 59 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({3, 59} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3, 59} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 59 ≤ w20Kappa 11 ({3, 59} : Finset ℕ) 59
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 59 ≤ D.factorization 59 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 59
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({3, 59} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({3, 59} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 ({3, 59} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3, 59} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 59 ≤ w20Kappa 17 ({3, 59} : Finset ℕ) 59
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 59 ≤ D.factorization 59 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 59
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({3, 59} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 17 ({3, 59} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({3, 59} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((1280 : ℚ) / 767) - w20Fprod (insert 59 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({3, 59} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((1280 : ℚ) / 767) - w20Fprod (insert 59 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({3, 59} : Finset ℕ)))) ≤ (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1280 : ℚ) / 767) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0185
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((1280 : ℝ) / 767) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((1280 : ℚ) / 767) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1280 : ℝ) / 767))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((1280 : ℝ) / 767)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1280 : ℝ) / 767)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1280 : ℚ) / 767) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((320 : ℚ) / 177) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 59 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 59
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 59 ({3, 7, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 59 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((320 : ℚ) / 177) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 59 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({59} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({59} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 59 ≤ w20Kappa 11 ({59} : Finset ℕ) 59
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 59 ≤ D.factorization 59 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 59
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({59} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({59} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 ({59} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({59} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 59 ≤ w20Kappa 17 ({59} : Finset ℕ) 59
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 59 ≤ D.factorization 59 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 59
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({59} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 17 ({59} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({59} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((320 : ℚ) / 177) - w20Fprod (insert 59 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({59} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((320 : ℚ) / 177) - w20Fprod (insert 59 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({59} : Finset ℕ)))) ≤ (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((320 : ℚ) / 177) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0186
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((320 : ℝ) / 177) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((320 : ℚ) / 177) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((320 : ℝ) / 177))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((320 : ℝ) / 177)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((320 : ℝ) / 177)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((320 : ℚ) / 177) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have htD : (((3968 : ℚ) / 2379) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 61 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 61
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 61 ({3, 7, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 61 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((3968 : ℚ) / 2379) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 61 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({3, 61} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3, 61} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 61 ≤ w20Kappa 11 ({3, 61} : Finset ℕ) 61
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 61 ≤ D.factorization 61 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 61
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({3, 61} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({3, 61} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 ({3, 61} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3, 61} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 61 ≤ w20Kappa 17 ({3, 61} : Finset ℕ) 61
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 61 ≤ D.factorization 61 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 61
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({3, 61} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 17 ({3, 61} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({3, 61} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((3968 : ℚ) / 2379) - w20Fprod (insert 61 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({3, 61} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((3968 : ℚ) / 2379) - w20Fprod (insert 61 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({3, 61} : Finset ℕ)))) ≤ (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((3968 : ℚ) / 2379) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0187
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((3968 : ℝ) / 2379) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((3968 : ℚ) / 2379) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((3968 : ℝ) / 2379))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((3968 : ℝ) / 2379)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((3968 : ℝ) / 2379)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((3968 : ℚ) / 2379) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((992 : ℚ) / 549) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 61 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 61
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 61 ({3, 7, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 61 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((992 : ℚ) / 549) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 61 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({61} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({61} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 61 ≤ w20Kappa 11 ({61} : Finset ℕ) 61
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 61 ≤ D.factorization 61 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 61
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({61} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({61} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 ({61} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({61} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 61 ≤ w20Kappa 17 ({61} : Finset ℕ) 61
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 61 ≤ D.factorization 61 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 61
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({61} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 17 ({61} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({61} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((992 : ℚ) / 549) - w20Fprod (insert 61 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({61} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((992 : ℚ) / 549) - w20Fprod (insert 61 ({3, 7, 13} : Finset ℕ)) (w20Kappa s ({61} : Finset ℕ)))) ≤ (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((992 : ℚ) / 549) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0188
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((992 : ℝ) / 549) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((992 : ℚ) / 549) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((992 : ℝ) / 549))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((992 : ℝ) / 549)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((992 : ℝ) / 549)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((992 : ℚ) / 549) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]

set_option maxHeartbeats 6400000 in
theorem w19gapA_qd_17 {M q D D' : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({3, 7, 17} : Finset ℕ)) (hqmem : q ∈ w12QsA) :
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
  have hsuppD : D.primeFactors = insert q ({3, 7, 17} : Finset ℕ) := by
    rw [w20_suppD_qd hq hDeq hD'0 hDne, hS']
  have hbq : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ p : ℕ, p ≠ q → D.factorization p = D'.factorization p := by
    intro p hpq
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hpq h.symm), zero_add]
  have hqPV : q ∉ ({3, 7, 11, 13, 17} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsA] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 7, 11, 13, 17} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hsubD' : D'.primeFactors ⊆ ({3, 7, 11, 13, 17} : Finset ℕ) := by
    have h := Nat.primeFactors_mono hD'dvdM hMne
    rwa [w20_betaA_supp hβ hpmax hModd hM0] at h
  have hR0val : (11 * 13 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((11 * 13 : ℕ)).primeFactors = ({11, 13} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 11 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 13 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 11, 13, 143} ⊆ ((11 * 13 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (11 * 13 : ℕ) ∣ M / D' := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hD'dvdM) (Nat.pos_of_ne_zero hD'0)).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hD'dvdM]
    show ((11 * 13 : ℕ)).factorization p ≤ M.factorization p - D'.factorization p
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
        have h2 : D'.factorization 11 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
        have h3 : 1 ≤ M.factorization 11 := (w20_betaA_min11 hβ)
        omega
      · have h1 : ((11 * 13 : ℕ)).factorization 13 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 13 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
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
    rw [hsuppD] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h | h | h <;> first | (subst h; simp at hqPV) | norm_num at h
  have hR0dvdMq : (11 * 13 : ℕ) ∣ (M * q) / D := by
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
  have hf7 : 1 ≤ D'.factorization 7 := by
    have hmem : 7 ∈ D'.primeFactors := by rw [hS']; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd7 : 7 ∣ D' := by
    have h1 : (7 : ℕ) ^ 1 ∣ D' := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hD'0).mpr hf7
    simpa using h1
  have hdvdD7 : 7 ∣ D := dvd_trans hdvd7 hdvdD2D
  have hf17 : 1 ≤ D'.factorization 17 := by
    have hmem : 17 ∈ D'.primeFactors := by rw [hS']; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd17 : 17 ∣ D' := by
    have h1 : (17 : ℕ) ^ 1 ∣ D' := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hD'0).mpr hf17
    simpa using h1
  have hdvdD17 : 17 ∣ D := dvd_trans hdvd17 hdvdD2D
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  have hpart : ∀ c : ℕ, (∑ e ∈ D.divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
      (∑ e ∈ D.divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) = I D :=
    fun c => w20_sum_inv_split hD0 c
  have hfamQD : (D : ℚ) * (∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi (M * q) (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := (M * q)) (D := D) (R0 := (11 * 13 : ℕ)) (X := D) (mul_ne_zero hMne hq.ne_zero) hDne hDdvdMq hR0dvdMq (by norm_num) hdisj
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
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · by_cases hb3 : D.factorization 3 ≤ 1
    · have hb3eq' : D'.factorization 3 = 1 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have hb3eqD : D.factorization 3 = 1 := by
        rw [hexpD 3 (haqD 3 (by decide))]
        exact hb3eq'
      have htD : (((1152 : ℚ) / 595) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 5 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 5
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 5 ({3, 7, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 5 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((1152 : ℚ) / 595) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 5 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)) := by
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
          · show e.factorization 7 ≤ w20Kappa 11 ({3, 5} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({3, 5} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3, 5} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 5 ≤ w20Kappa 13 ({3, 5} : Finset ℕ) 5
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 5 ≤ D.factorization 5 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 5
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({3, 5} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 ({3, 5} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({3, 5} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((1152 : ℚ) / 595) - w20Fprod (insert 5 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((1152 : ℚ) / 595) - w20Fprod (insert 5 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)))) ≤ (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1152 : ℚ) / 595) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0189
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((1152 : ℝ) / 595) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((1152 : ℚ) / 595) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1152 : ℝ) / 595))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((1152 : ℝ) / 595)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1152 : ℝ) / 595)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1152 : ℚ) / 595) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((1248 : ℚ) / 595) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 5 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 5
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 5 ({3, 7, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 5 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((1248 : ℚ) / 595) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      exfalso
      have h2 : (2 : ℚ) ≤ (((1248 : ℚ) / 595) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
  · by_cases hb3 : D.factorization 3 ≤ 1
    · have hb3eq' : D'.factorization 3 = 1 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have hb3eqD : D.factorization 3 = 1 := by
        rw [hexpD 3 (haqD 3 (by decide))]
        exact hb3eq'
      have htD : (((3840 : ℚ) / 2261) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 19 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 19
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 19 ({3, 7, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 19 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((3840 : ℚ) / 2261) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 19 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({3, 19} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3, 19} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 19 ≤ w20Kappa 11 ({3, 19} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 19 ≤ D.factorization 19 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 19
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({3, 19} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({3, 19} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({3, 19} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3, 19} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 19 ≤ w20Kappa 13 ({3, 19} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 19 ≤ D.factorization 19 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 19
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({3, 19} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 ({3, 19} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({3, 19} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((3840 : ℚ) / 2261) - w20Fprod (insert 19 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({3, 19} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((3840 : ℚ) / 2261) - w20Fprod (insert 19 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({3, 19} : Finset ℕ)))) ≤ (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((3840 : ℚ) / 2261) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0190
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((3840 : ℝ) / 2261) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((3840 : ℚ) / 2261) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((3840 : ℝ) / 2261))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((3840 : ℝ) / 2261)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((3840 : ℝ) / 2261)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((3840 : ℚ) / 2261) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((4160 : ℚ) / 2261) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 19 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 19
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 19 ({3, 7, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 19 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((4160 : ℚ) / 2261) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 19 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({19} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({19} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 19 ≤ w20Kappa 11 ({19} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 19 ≤ D.factorization 19 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 19
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({19} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({19} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({19} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({19} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 19 ≤ w20Kappa 13 ({19} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 19 ≤ D.factorization 19 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 19
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({19} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 ({19} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({19} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((4160 : ℚ) / 2261) - w20Fprod (insert 19 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({19} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((4160 : ℚ) / 2261) - w20Fprod (insert 19 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({19} : Finset ℕ)))) ≤ (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((4160 : ℚ) / 2261) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0191
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((4160 : ℝ) / 2261) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((4160 : ℚ) / 2261) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((4160 : ℝ) / 2261))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((4160 : ℝ) / 2261)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((4160 : ℝ) / 2261)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((4160 : ℚ) / 2261) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have htD : (((4608 : ℚ) / 2737) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 23 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 23
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 23 ({3, 7, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 23 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((4608 : ℚ) / 2737) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 23 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({3, 23} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3, 23} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 23 ≤ w20Kappa 11 ({3, 23} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 23 ≤ D.factorization 23 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 23
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({3, 23} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({3, 23} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({3, 23} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3, 23} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 23 ≤ w20Kappa 13 ({3, 23} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 23 ≤ D.factorization 23 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 23
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({3, 23} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 ({3, 23} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({3, 23} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((4608 : ℚ) / 2737) - w20Fprod (insert 23 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({3, 23} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((4608 : ℚ) / 2737) - w20Fprod (insert 23 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({3, 23} : Finset ℕ)))) ≤ (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((4608 : ℚ) / 2737) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0192
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((4608 : ℝ) / 2737) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((4608 : ℚ) / 2737) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((4608 : ℝ) / 2737))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((4608 : ℝ) / 2737)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((4608 : ℝ) / 2737)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((4608 : ℚ) / 2737) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((4992 : ℚ) / 2737) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 23 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 23
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 23 ({3, 7, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 23 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((4992 : ℚ) / 2737) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 23 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({23} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({23} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 23 ≤ w20Kappa 11 ({23} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 23 ≤ D.factorization 23 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 23
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({23} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({23} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({23} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({23} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 23 ≤ w20Kappa 13 ({23} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 23 ≤ D.factorization 23 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 23
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({23} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 ({23} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({23} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((4992 : ℚ) / 2737) - w20Fprod (insert 23 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({23} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((4992 : ℚ) / 2737) - w20Fprod (insert 23 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({23} : Finset ℕ)))) ≤ (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((4992 : ℚ) / 2737) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0193
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((4992 : ℝ) / 2737) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((4992 : ℚ) / 2737) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((4992 : ℝ) / 2737))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((4992 : ℝ) / 2737)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((4992 : ℝ) / 2737)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((4992 : ℚ) / 2737) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have htD : (((5760 : ℚ) / 3451) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 29 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 29
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 29 ({3, 7, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 29 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((5760 : ℚ) / 3451) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 29 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)) := by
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
          · show e.factorization 7 ≤ w20Kappa 11 ({3, 29} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({3, 29} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3, 29} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 29 ≤ w20Kappa 13 ({3, 29} : Finset ℕ) 29
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 29 ≤ D.factorization 29 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 29
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({3, 29} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 ({3, 29} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({3, 29} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 3451) - w20Fprod (insert 29 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 3451) - w20Fprod (insert 29 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)))) ≤ (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((5760 : ℚ) / 3451) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0194
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((5760 : ℝ) / 3451) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((5760 : ℚ) / 3451) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((5760 : ℝ) / 3451))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((5760 : ℝ) / 3451)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((5760 : ℝ) / 3451)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((5760 : ℚ) / 3451) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((6240 : ℚ) / 3451) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 29 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 29
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 29 ({3, 7, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 29 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((6240 : ℚ) / 3451) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 29 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) := by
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
          · show e.factorization 7 ≤ w20Kappa 11 ({29} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({29} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({29} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 29 ≤ w20Kappa 13 ({29} : Finset ℕ) 29
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 29 ≤ D.factorization 29 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 29
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({29} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 ({29} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({29} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((6240 : ℚ) / 3451) - w20Fprod (insert 29 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((6240 : ℚ) / 3451) - w20Fprod (insert 29 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)))) ≤ (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((6240 : ℚ) / 3451) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0195
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((6240 : ℝ) / 3451) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((6240 : ℚ) / 3451) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((6240 : ℝ) / 3451))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((6240 : ℝ) / 3451)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((6240 : ℝ) / 3451)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((6240 : ℚ) / 3451) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have htD : (((6144 : ℚ) / 3689) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 31 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 31
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 31 ({3, 7, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 31 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((6144 : ℚ) / 3689) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 31 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({3, 31} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3, 31} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 31 ≤ w20Kappa 11 ({3, 31} : Finset ℕ) 31
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 31 ≤ D.factorization 31 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 31
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({3, 31} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({3, 31} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({3, 31} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3, 31} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 31 ≤ w20Kappa 13 ({3, 31} : Finset ℕ) 31
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 31 ≤ D.factorization 31 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 31
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({3, 31} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 ({3, 31} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({3, 31} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((6144 : ℚ) / 3689) - w20Fprod (insert 31 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({3, 31} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((6144 : ℚ) / 3689) - w20Fprod (insert 31 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({3, 31} : Finset ℕ)))) ≤ (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((6144 : ℚ) / 3689) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0196
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((6144 : ℝ) / 3689) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((6144 : ℚ) / 3689) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((6144 : ℝ) / 3689))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((6144 : ℝ) / 3689)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((6144 : ℝ) / 3689)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((6144 : ℚ) / 3689) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((6656 : ℚ) / 3689) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 31 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 31
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 31 ({3, 7, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 31 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((6656 : ℚ) / 3689) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 31 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({31} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({31} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 31 ≤ w20Kappa 11 ({31} : Finset ℕ) 31
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 31 ≤ D.factorization 31 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 31
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({31} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({31} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({31} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({31} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 31 ≤ w20Kappa 13 ({31} : Finset ℕ) 31
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 31 ≤ D.factorization 31 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 31
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({31} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 ({31} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({31} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((6656 : ℚ) / 3689) - w20Fprod (insert 31 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({31} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((6656 : ℚ) / 3689) - w20Fprod (insert 31 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({31} : Finset ℕ)))) ≤ (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((6656 : ℚ) / 3689) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0197
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((6656 : ℝ) / 3689) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((6656 : ℚ) / 3689) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((6656 : ℝ) / 3689))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((6656 : ℝ) / 3689)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((6656 : ℝ) / 3689)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((6656 : ℚ) / 3689) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have htD : (((7296 : ℚ) / 4403) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 37 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 37
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 37 ({3, 7, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 37 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((7296 : ℚ) / 4403) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 37 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({3, 37} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3, 37} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 37 ≤ w20Kappa 11 ({3, 37} : Finset ℕ) 37
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 37 ≤ D.factorization 37 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 37
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({3, 37} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({3, 37} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({3, 37} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3, 37} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 37 ≤ w20Kappa 13 ({3, 37} : Finset ℕ) 37
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 37 ≤ D.factorization 37 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 37
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({3, 37} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 ({3, 37} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({3, 37} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((7296 : ℚ) / 4403) - w20Fprod (insert 37 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({3, 37} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((7296 : ℚ) / 4403) - w20Fprod (insert 37 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({3, 37} : Finset ℕ)))) ≤ (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((7296 : ℚ) / 4403) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0198
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((7296 : ℝ) / 4403) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((7296 : ℚ) / 4403) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((7296 : ℝ) / 4403))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((7296 : ℝ) / 4403)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((7296 : ℝ) / 4403)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((7296 : ℚ) / 4403) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((7904 : ℚ) / 4403) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 37 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 37
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 37 ({3, 7, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 37 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((7904 : ℚ) / 4403) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 37 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({37} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({37} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 37 ≤ w20Kappa 11 ({37} : Finset ℕ) 37
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 37 ≤ D.factorization 37 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 37
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({37} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({37} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({37} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({37} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 37 ≤ w20Kappa 13 ({37} : Finset ℕ) 37
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 37 ≤ D.factorization 37 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 37
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({37} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 ({37} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({37} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((7904 : ℚ) / 4403) - w20Fprod (insert 37 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({37} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((7904 : ℚ) / 4403) - w20Fprod (insert 37 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({37} : Finset ℕ)))) ≤ (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((7904 : ℚ) / 4403) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0199
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((7904 : ℝ) / 4403) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((7904 : ℚ) / 4403) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((7904 : ℝ) / 4403))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((7904 : ℝ) / 4403)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((7904 : ℝ) / 4403)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((7904 : ℚ) / 4403) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have htD : (((1152 : ℚ) / 697) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 41 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 41
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 41 ({3, 7, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 41 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((1152 : ℚ) / 697) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 41 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({3, 41} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3, 41} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 41 ≤ w20Kappa 11 ({3, 41} : Finset ℕ) 41
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 41 ≤ D.factorization 41 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 41
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({3, 41} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({3, 41} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({3, 41} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3, 41} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 41 ≤ w20Kappa 13 ({3, 41} : Finset ℕ) 41
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 41 ≤ D.factorization 41 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 41
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({3, 41} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 ({3, 41} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({3, 41} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((1152 : ℚ) / 697) - w20Fprod (insert 41 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({3, 41} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((1152 : ℚ) / 697) - w20Fprod (insert 41 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({3, 41} : Finset ℕ)))) ≤ (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1152 : ℚ) / 697) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0200
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((1152 : ℝ) / 697) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((1152 : ℚ) / 697) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1152 : ℝ) / 697))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((1152 : ℝ) / 697)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1152 : ℝ) / 697)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1152 : ℚ) / 697) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((1248 : ℚ) / 697) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 41 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 41
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 41 ({3, 7, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 41 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((1248 : ℚ) / 697) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 41 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({41} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({41} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 41 ≤ w20Kappa 11 ({41} : Finset ℕ) 41
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 41 ≤ D.factorization 41 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 41
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({41} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({41} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({41} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({41} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 41 ≤ w20Kappa 13 ({41} : Finset ℕ) 41
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 41 ≤ D.factorization 41 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 41
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({41} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 ({41} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({41} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((1248 : ℚ) / 697) - w20Fprod (insert 41 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({41} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((1248 : ℚ) / 697) - w20Fprod (insert 41 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({41} : Finset ℕ)))) ≤ (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1248 : ℚ) / 697) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0201
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((1248 : ℝ) / 697) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((1248 : ℚ) / 697) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1248 : ℝ) / 697))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((1248 : ℝ) / 697)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1248 : ℝ) / 697)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1248 : ℚ) / 697) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have htD : (((8448 : ℚ) / 5117) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 43 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 43
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 43 ({3, 7, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 43 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((8448 : ℚ) / 5117) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 43 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({3, 43} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3, 43} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 43 ≤ w20Kappa 11 ({3, 43} : Finset ℕ) 43
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 43 ≤ D.factorization 43 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 43
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({3, 43} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({3, 43} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({3, 43} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3, 43} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 43 ≤ w20Kappa 13 ({3, 43} : Finset ℕ) 43
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 43 ≤ D.factorization 43 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 43
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({3, 43} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 ({3, 43} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({3, 43} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((8448 : ℚ) / 5117) - w20Fprod (insert 43 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({3, 43} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((8448 : ℚ) / 5117) - w20Fprod (insert 43 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({3, 43} : Finset ℕ)))) ≤ (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((8448 : ℚ) / 5117) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0202
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((8448 : ℝ) / 5117) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((8448 : ℚ) / 5117) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((8448 : ℝ) / 5117))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((8448 : ℝ) / 5117)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((8448 : ℝ) / 5117)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((8448 : ℚ) / 5117) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((9152 : ℚ) / 5117) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 43 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 43
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 43 ({3, 7, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 43 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((9152 : ℚ) / 5117) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 43 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({43} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({43} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 43 ≤ w20Kappa 11 ({43} : Finset ℕ) 43
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 43 ≤ D.factorization 43 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 43
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({43} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({43} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({43} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({43} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 43 ≤ w20Kappa 13 ({43} : Finset ℕ) 43
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 43 ≤ D.factorization 43 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 43
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({43} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 ({43} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({43} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((9152 : ℚ) / 5117) - w20Fprod (insert 43 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({43} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((9152 : ℚ) / 5117) - w20Fprod (insert 43 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({43} : Finset ℕ)))) ≤ (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((9152 : ℚ) / 5117) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0203
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((9152 : ℝ) / 5117) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((9152 : ℚ) / 5117) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((9152 : ℝ) / 5117))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((9152 : ℝ) / 5117)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((9152 : ℝ) / 5117)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((9152 : ℚ) / 5117) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have htD : (((9216 : ℚ) / 5593) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 47 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 47
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 47 ({3, 7, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 47 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((9216 : ℚ) / 5593) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 47 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({3, 47} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3, 47} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 47 ≤ w20Kappa 11 ({3, 47} : Finset ℕ) 47
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 47 ≤ D.factorization 47 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 47
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({3, 47} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({3, 47} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({3, 47} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3, 47} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 47 ≤ w20Kappa 13 ({3, 47} : Finset ℕ) 47
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 47 ≤ D.factorization 47 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 47
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({3, 47} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 ({3, 47} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({3, 47} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((9216 : ℚ) / 5593) - w20Fprod (insert 47 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({3, 47} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((9216 : ℚ) / 5593) - w20Fprod (insert 47 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({3, 47} : Finset ℕ)))) ≤ (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((9216 : ℚ) / 5593) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0204
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((9216 : ℝ) / 5593) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((9216 : ℚ) / 5593) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((9216 : ℝ) / 5593))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((9216 : ℝ) / 5593)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((9216 : ℝ) / 5593)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((9216 : ℚ) / 5593) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((9984 : ℚ) / 5593) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 47 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 47
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 47 ({3, 7, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 47 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((9984 : ℚ) / 5593) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 47 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({47} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({47} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 47 ≤ w20Kappa 11 ({47} : Finset ℕ) 47
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 47 ≤ D.factorization 47 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 47
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({47} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({47} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({47} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({47} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 47 ≤ w20Kappa 13 ({47} : Finset ℕ) 47
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 47 ≤ D.factorization 47 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 47
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({47} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 ({47} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({47} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((9984 : ℚ) / 5593) - w20Fprod (insert 47 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({47} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((9984 : ℚ) / 5593) - w20Fprod (insert 47 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({47} : Finset ℕ)))) ≤ (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((9984 : ℚ) / 5593) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0205
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((9984 : ℝ) / 5593) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((9984 : ℚ) / 5593) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((9984 : ℝ) / 5593))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((9984 : ℝ) / 5593)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((9984 : ℝ) / 5593)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((9984 : ℚ) / 5593) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have htD : (((10368 : ℚ) / 6307) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 53 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 53
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 53 ({3, 7, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 53 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((10368 : ℚ) / 6307) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 53 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({3, 53} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3, 53} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 53 ≤ w20Kappa 11 ({3, 53} : Finset ℕ) 53
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 53 ≤ D.factorization 53 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 53
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({3, 53} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({3, 53} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({3, 53} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3, 53} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 53 ≤ w20Kappa 13 ({3, 53} : Finset ℕ) 53
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 53 ≤ D.factorization 53 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 53
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({3, 53} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 ({3, 53} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({3, 53} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((10368 : ℚ) / 6307) - w20Fprod (insert 53 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({3, 53} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((10368 : ℚ) / 6307) - w20Fprod (insert 53 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({3, 53} : Finset ℕ)))) ≤ (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((10368 : ℚ) / 6307) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0206
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((10368 : ℝ) / 6307) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((10368 : ℚ) / 6307) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((10368 : ℝ) / 6307))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((10368 : ℝ) / 6307)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((10368 : ℝ) / 6307)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((10368 : ℚ) / 6307) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((11232 : ℚ) / 6307) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 53 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 53
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 53 ({3, 7, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 53 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((11232 : ℚ) / 6307) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 53 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({53} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({53} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 53 ≤ w20Kappa 11 ({53} : Finset ℕ) 53
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 53 ≤ D.factorization 53 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 53
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({53} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({53} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({53} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({53} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 53 ≤ w20Kappa 13 ({53} : Finset ℕ) 53
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 53 ≤ D.factorization 53 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 53
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({53} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 ({53} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({53} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((11232 : ℚ) / 6307) - w20Fprod (insert 53 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({53} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((11232 : ℚ) / 6307) - w20Fprod (insert 53 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({53} : Finset ℕ)))) ≤ (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((11232 : ℚ) / 6307) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0207
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((11232 : ℝ) / 6307) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((11232 : ℚ) / 6307) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((11232 : ℝ) / 6307))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((11232 : ℝ) / 6307)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((11232 : ℝ) / 6307)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((11232 : ℚ) / 6307) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have htD : (((11520 : ℚ) / 7021) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 59 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 59
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 59 ({3, 7, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 59 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((11520 : ℚ) / 7021) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 59 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({3, 59} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3, 59} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 59 ≤ w20Kappa 11 ({3, 59} : Finset ℕ) 59
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 59 ≤ D.factorization 59 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 59
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({3, 59} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({3, 59} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({3, 59} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3, 59} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 59 ≤ w20Kappa 13 ({3, 59} : Finset ℕ) 59
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 59 ≤ D.factorization 59 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 59
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({3, 59} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 ({3, 59} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({3, 59} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((11520 : ℚ) / 7021) - w20Fprod (insert 59 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({3, 59} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((11520 : ℚ) / 7021) - w20Fprod (insert 59 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({3, 59} : Finset ℕ)))) ≤ (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((11520 : ℚ) / 7021) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0208
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((11520 : ℝ) / 7021) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((11520 : ℚ) / 7021) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((11520 : ℝ) / 7021))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((11520 : ℝ) / 7021)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((11520 : ℝ) / 7021)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((11520 : ℚ) / 7021) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((12480 : ℚ) / 7021) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 59 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 59
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 59 ({3, 7, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 59 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((12480 : ℚ) / 7021) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 59 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({59} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({59} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 59 ≤ w20Kappa 11 ({59} : Finset ℕ) 59
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 59 ≤ D.factorization 59 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 59
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({59} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({59} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({59} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({59} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 59 ≤ w20Kappa 13 ({59} : Finset ℕ) 59
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 59 ≤ D.factorization 59 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 59
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({59} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 ({59} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({59} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((12480 : ℚ) / 7021) - w20Fprod (insert 59 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({59} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((12480 : ℚ) / 7021) - w20Fprod (insert 59 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({59} : Finset ℕ)))) ≤ (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((12480 : ℚ) / 7021) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0209
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((12480 : ℝ) / 7021) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((12480 : ℚ) / 7021) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((12480 : ℝ) / 7021))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((12480 : ℝ) / 7021)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((12480 : ℝ) / 7021)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((12480 : ℚ) / 7021) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have htD : (((11904 : ℚ) / 7259) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 61 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 61
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 61 ({3, 7, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 61 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((11904 : ℚ) / 7259) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 61 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({3, 61} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3, 61} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 61 ≤ w20Kappa 11 ({3, 61} : Finset ℕ) 61
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 61 ≤ D.factorization 61 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 61
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({3, 61} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({3, 61} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({3, 61} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3, 61} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 61 ≤ w20Kappa 13 ({3, 61} : Finset ℕ) 61
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 61 ≤ D.factorization 61 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 61
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({3, 61} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 ({3, 61} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({3, 61} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((11904 : ℚ) / 7259) - w20Fprod (insert 61 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({3, 61} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((11904 : ℚ) / 7259) - w20Fprod (insert 61 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({3, 61} : Finset ℕ)))) ≤ (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((11904 : ℚ) / 7259) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0210
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((11904 : ℝ) / 7259) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((11904 : ℚ) / 7259) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((11904 : ℝ) / 7259))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((11904 : ℝ) / 7259)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((11904 : ℝ) / 7259)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((11904 : ℚ) / 7259) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((12896 : ℚ) / 7259) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 61 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 61
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 61 ({3, 7, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 61 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((12896 : ℚ) / 7259) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 61 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({61} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({61} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 61 ≤ w20Kappa 11 ({61} : Finset ℕ) 61
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 61 ≤ D.factorization 61 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 61
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 11 ({61} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({61} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 11 ({61} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({61} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 61 ≤ w20Kappa 13 ({61} : Finset ℕ) 61
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 61 ≤ D.factorization 61 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 61
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({61} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 ({61} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({61} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((12896 : ℚ) / 7259) - w20Fprod (insert 61 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({61} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (((12896 : ℚ) / 7259) - w20Fprod (insert 61 ({3, 7, 17} : Finset ℕ)) (w20Kappa s ({61} : Finset ℕ)))) ≤ (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((12896 : ℚ) / 7259) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0211
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((12896 : ℝ) / 7259) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((12896 : ℚ) / 7259) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((12896 : ℝ) / 7259))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((12896 : ℝ) / 7259)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((12896 : ℝ) / 7259)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((12896 : ℚ) / 7259) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]

set_option maxHeartbeats 6400000 in
theorem w19gapA_qd_18 {M q D D' : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({3, 11, 13} : Finset ℕ)) (hqmem : q ∈ w12QsA) :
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
  have hsuppD : D.primeFactors = insert q ({3, 11, 13} : Finset ℕ) := by
    rw [w20_suppD_qd hq hDeq hD'0 hDne, hS']
  have hbq : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ p : ℕ, p ≠ q → D.factorization p = D'.factorization p := by
    intro p hpq
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hpq h.symm), zero_add]
  have hqPV : q ∉ ({3, 7, 11, 13, 17} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsA] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 7, 11, 13, 17} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hsubD' : D'.primeFactors ⊆ ({3, 7, 11, 13, 17} : Finset ℕ) := by
    have h := Nat.primeFactors_mono hD'dvdM hMne
    rwa [w20_betaA_supp hβ hpmax hModd hM0] at h
  have hR0val : (7 * 17 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((7 * 17 : ℕ)).primeFactors = ({7, 17} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 7 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 17 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 7, 17, 119} ⊆ ((7 * 17 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (7 * 17 : ℕ) ∣ M / D' := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hD'dvdM) (Nat.pos_of_ne_zero hD'0)).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hD'dvdM]
    show ((7 * 17 : ℕ)).factorization p ≤ M.factorization p - D'.factorization p
    by_cases hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((7 * 17 : ℕ)).factorization 3 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((7 * 17 : ℕ)).factorization 7 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 7 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
        have h3 : 1 ≤ M.factorization 7 := (w20_betaA_min7 hβ)
        omega
      · have h1 : ((7 * 17 : ℕ)).factorization 11 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((7 * 17 : ℕ)).factorization 13 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((7 * 17 : ℕ)).factorization 17 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 17 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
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
    rw [hsuppD] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h | h | h <;> first | (subst h; simp at hqPV) | norm_num at h
  have hR0dvdMq : (7 * 17 : ℕ) ∣ (M * q) / D := by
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
  have hf13 : 1 ≤ D'.factorization 13 := by
    have hmem : 13 ∈ D'.primeFactors := by rw [hS']; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd13 : 13 ∣ D' := by
    have h1 : (13 : ℕ) ^ 1 ∣ D' := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hD'0).mpr hf13
    simpa using h1
  have hdvdD13 : 13 ∣ D := dvd_trans hdvd13 hdvdD2D
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  have hpart : ∀ c : ℕ, (∑ e ∈ D.divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
      (∑ e ∈ D.divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) = I D :=
    fun c => w20_sum_inv_split hD0 c
  have hfamQD : (D : ℚ) * (∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi (M * q) (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := (M * q)) (D := D) (R0 := (7 * 17 : ℕ)) (X := D) (mul_ne_zero hMne hq.ne_zero) hDne hDdvdMq hR0dvdMq (by norm_num) hdisj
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
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · by_cases hb3 : D.factorization 3 ≤ 1
    · have hb3eq' : D'.factorization 3 = 1 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have hb3eqD : D.factorization 3 = 1 := by
        rw [hexpD 3 (haqD 3 (by decide))]
        exact hb3eq'
      have htD : (((1344 : ℚ) / 715) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 5 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 5
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 5 ({3, 11, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 5 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((1344 : ℚ) / 715) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 5 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3, 5} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 5 ≤ w20Kappa 7 ({3, 5} : Finset ℕ) 5
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 5 ≤ D.factorization 5 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 5
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({3, 5} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3, 5} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({3, 5} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((1344 : ℚ) / 715) - w20Fprod (insert 5 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((1344 : ℚ) / 715) - w20Fprod (insert 5 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)))) ≤ (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1344 : ℚ) / 715) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0212
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((1344 : ℝ) / 715) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((1344 : ℚ) / 715) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1344 : ℝ) / 715))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((1344 : ℝ) / 715)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1344 : ℝ) / 715)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1344 : ℚ) / 715) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((112 : ℚ) / 55) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 5 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 5
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 5 ({3, 11, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 5 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((112 : ℚ) / 55) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      exfalso
      have h2 : (2 : ℚ) ≤ (((112 : ℚ) / 55) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
  · by_cases hb3 : D.factorization 3 ≤ 1
    · have hb3eq' : D'.factorization 3 = 1 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have hb3eqD : D.factorization 3 = 1 := by
        rw [hexpD 3 (haqD 3 (by decide))]
        exact hb3eq'
      have htD : (((4480 : ℚ) / 2717) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 19 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 19
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 19 ({3, 11, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 19 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((4480 : ℚ) / 2717) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 19 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({3, 19} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3, 19} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 19 ≤ w20Kappa 7 ({3, 19} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 19 ≤ D.factorization 19 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 19
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({3, 19} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3, 19} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({3, 19} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3, 19} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 19 ≤ w20Kappa 17 ({3, 19} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 19 ≤ D.factorization 19 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 19
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({3, 19} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 ({3, 19} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({3, 19} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((4480 : ℚ) / 2717) - w20Fprod (insert 19 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({3, 19} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((4480 : ℚ) / 2717) - w20Fprod (insert 19 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({3, 19} : Finset ℕ)))) ≤ (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((4480 : ℚ) / 2717) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0213
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((4480 : ℝ) / 2717) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((4480 : ℚ) / 2717) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((4480 : ℝ) / 2717))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((4480 : ℝ) / 2717)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((4480 : ℝ) / 2717)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((4480 : ℚ) / 2717) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((1120 : ℚ) / 627) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 19 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 19
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 19 ({3, 11, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 19 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((1120 : ℚ) / 627) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 19 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({19} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({19} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 19 ≤ w20Kappa 7 ({19} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 19 ≤ D.factorization 19 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 19
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({19} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({19} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({19} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({19} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 19 ≤ w20Kappa 17 ({19} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 19 ≤ D.factorization 19 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 19
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({19} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 ({19} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({19} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((1120 : ℚ) / 627) - w20Fprod (insert 19 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({19} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((1120 : ℚ) / 627) - w20Fprod (insert 19 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({19} : Finset ℕ)))) ≤ (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1120 : ℚ) / 627) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0214
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((1120 : ℝ) / 627) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((1120 : ℚ) / 627) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1120 : ℝ) / 627))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((1120 : ℝ) / 627)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1120 : ℝ) / 627)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1120 : ℚ) / 627) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have htD : (((5376 : ℚ) / 3289) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 23 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 23
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 23 ({3, 11, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 23 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((5376 : ℚ) / 3289) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 23 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({3, 23} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3, 23} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 23 ≤ w20Kappa 7 ({3, 23} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 23 ≤ D.factorization 23 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 23
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({3, 23} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3, 23} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({3, 23} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3, 23} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 23 ≤ w20Kappa 17 ({3, 23} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 23 ≤ D.factorization 23 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 23
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({3, 23} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 ({3, 23} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({3, 23} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((5376 : ℚ) / 3289) - w20Fprod (insert 23 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({3, 23} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((5376 : ℚ) / 3289) - w20Fprod (insert 23 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({3, 23} : Finset ℕ)))) ≤ (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((5376 : ℚ) / 3289) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0215
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((5376 : ℝ) / 3289) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((5376 : ℚ) / 3289) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((5376 : ℝ) / 3289))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((5376 : ℝ) / 3289)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((5376 : ℝ) / 3289)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((5376 : ℚ) / 3289) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((448 : ℚ) / 253) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 23 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 23
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 23 ({3, 11, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 23 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((448 : ℚ) / 253) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 23 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({23} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({23} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 23 ≤ w20Kappa 7 ({23} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 23 ≤ D.factorization 23 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 23
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({23} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({23} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({23} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({23} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 23 ≤ w20Kappa 17 ({23} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 23 ≤ D.factorization 23 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 23
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({23} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 ({23} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({23} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((448 : ℚ) / 253) - w20Fprod (insert 23 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({23} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((448 : ℚ) / 253) - w20Fprod (insert 23 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({23} : Finset ℕ)))) ≤ (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((448 : ℚ) / 253) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0216
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((448 : ℝ) / 253) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((448 : ℚ) / 253) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((448 : ℝ) / 253))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((448 : ℝ) / 253)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((448 : ℝ) / 253)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((448 : ℚ) / 253) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have htD : (((6720 : ℚ) / 4147) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 29 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 29
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 29 ({3, 11, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 29 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((6720 : ℚ) / 4147) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 29 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3, 29} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 29 ≤ w20Kappa 7 ({3, 29} : Finset ℕ) 29
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 29 ≤ D.factorization 29 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 29
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({3, 29} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3, 29} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({3, 29} : Finset ℕ) 13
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
          · show e.factorization 11 ≤ w20Kappa 17 ({3, 29} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({3, 29} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((6720 : ℚ) / 4147) - w20Fprod (insert 29 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((6720 : ℚ) / 4147) - w20Fprod (insert 29 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)))) ≤ (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((6720 : ℚ) / 4147) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0217
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((6720 : ℝ) / 4147) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((6720 : ℚ) / 4147) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((6720 : ℝ) / 4147))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((6720 : ℝ) / 4147)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((6720 : ℝ) / 4147)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((6720 : ℚ) / 4147) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((560 : ℚ) / 319) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 29 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 29
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 29 ({3, 11, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 29 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((560 : ℚ) / 319) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 29 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({29} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 29 ≤ w20Kappa 7 ({29} : Finset ℕ) 29
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 29 ≤ D.factorization 29 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 29
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({29} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({29} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({29} : Finset ℕ) 13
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
          · show e.factorization 11 ≤ w20Kappa 17 ({29} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({29} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((560 : ℚ) / 319) - w20Fprod (insert 29 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((560 : ℚ) / 319) - w20Fprod (insert 29 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)))) ≤ (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((560 : ℚ) / 319) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0218
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((560 : ℝ) / 319) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((560 : ℚ) / 319) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((560 : ℝ) / 319))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((560 : ℝ) / 319)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((560 : ℝ) / 319)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((560 : ℚ) / 319) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have htD : (((7168 : ℚ) / 4433) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 31 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 31
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 31 ({3, 11, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 31 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((7168 : ℚ) / 4433) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 31 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({3, 31} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3, 31} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 31 ≤ w20Kappa 7 ({3, 31} : Finset ℕ) 31
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 31 ≤ D.factorization 31 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 31
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({3, 31} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3, 31} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({3, 31} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3, 31} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 31 ≤ w20Kappa 17 ({3, 31} : Finset ℕ) 31
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 31 ≤ D.factorization 31 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 31
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({3, 31} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 ({3, 31} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({3, 31} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((7168 : ℚ) / 4433) - w20Fprod (insert 31 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({3, 31} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((7168 : ℚ) / 4433) - w20Fprod (insert 31 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({3, 31} : Finset ℕ)))) ≤ (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((7168 : ℚ) / 4433) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0219
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((7168 : ℝ) / 4433) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((7168 : ℚ) / 4433) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((7168 : ℝ) / 4433))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((7168 : ℝ) / 4433)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((7168 : ℝ) / 4433)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((7168 : ℚ) / 4433) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((1792 : ℚ) / 1023) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 31 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 31
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 31 ({3, 11, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 31 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((1792 : ℚ) / 1023) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 31 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({31} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({31} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 31 ≤ w20Kappa 7 ({31} : Finset ℕ) 31
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 31 ≤ D.factorization 31 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 31
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({31} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({31} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({31} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({31} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 31 ≤ w20Kappa 17 ({31} : Finset ℕ) 31
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 31 ≤ D.factorization 31 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 31
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({31} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 ({31} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({31} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((1792 : ℚ) / 1023) - w20Fprod (insert 31 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({31} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((1792 : ℚ) / 1023) - w20Fprod (insert 31 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({31} : Finset ℕ)))) ≤ (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1792 : ℚ) / 1023) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0220
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((1792 : ℝ) / 1023) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((1792 : ℚ) / 1023) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1792 : ℝ) / 1023))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((1792 : ℝ) / 1023)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1792 : ℝ) / 1023)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1792 : ℚ) / 1023) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have htD : (((8512 : ℚ) / 5291) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 37 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 37
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 37 ({3, 11, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 37 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((8512 : ℚ) / 5291) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 37 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({3, 37} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3, 37} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 37 ≤ w20Kappa 7 ({3, 37} : Finset ℕ) 37
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 37 ≤ D.factorization 37 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 37
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({3, 37} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3, 37} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({3, 37} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3, 37} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 37 ≤ w20Kappa 17 ({3, 37} : Finset ℕ) 37
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 37 ≤ D.factorization 37 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 37
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({3, 37} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 ({3, 37} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({3, 37} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((8512 : ℚ) / 5291) - w20Fprod (insert 37 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({3, 37} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((8512 : ℚ) / 5291) - w20Fprod (insert 37 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({3, 37} : Finset ℕ)))) ≤ (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((8512 : ℚ) / 5291) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0221
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((8512 : ℝ) / 5291) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((8512 : ℚ) / 5291) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((8512 : ℝ) / 5291))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((8512 : ℝ) / 5291)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((8512 : ℝ) / 5291)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((8512 : ℚ) / 5291) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((2128 : ℚ) / 1221) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 37 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 37
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 37 ({3, 11, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 37 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((2128 : ℚ) / 1221) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 37 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({37} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({37} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 37 ≤ w20Kappa 7 ({37} : Finset ℕ) 37
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 37 ≤ D.factorization 37 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 37
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({37} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({37} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({37} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({37} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 37 ≤ w20Kappa 17 ({37} : Finset ℕ) 37
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 37 ≤ D.factorization 37 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 37
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({37} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 ({37} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({37} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((2128 : ℚ) / 1221) - w20Fprod (insert 37 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({37} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((2128 : ℚ) / 1221) - w20Fprod (insert 37 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({37} : Finset ℕ)))) ≤ (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((2128 : ℚ) / 1221) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0222
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((2128 : ℝ) / 1221) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((2128 : ℚ) / 1221) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((2128 : ℝ) / 1221))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((2128 : ℝ) / 1221)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((2128 : ℝ) / 1221)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((2128 : ℚ) / 1221) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have htD : (((9408 : ℚ) / 5863) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 41 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 41
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 41 ({3, 11, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 41 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((9408 : ℚ) / 5863) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 41 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({3, 41} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3, 41} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 41 ≤ w20Kappa 7 ({3, 41} : Finset ℕ) 41
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 41 ≤ D.factorization 41 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 41
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({3, 41} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3, 41} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({3, 41} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3, 41} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 41 ≤ w20Kappa 17 ({3, 41} : Finset ℕ) 41
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 41 ≤ D.factorization 41 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 41
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({3, 41} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 ({3, 41} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({3, 41} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((9408 : ℚ) / 5863) - w20Fprod (insert 41 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({3, 41} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((9408 : ℚ) / 5863) - w20Fprod (insert 41 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({3, 41} : Finset ℕ)))) ≤ (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((9408 : ℚ) / 5863) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0223
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((9408 : ℝ) / 5863) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((9408 : ℚ) / 5863) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((9408 : ℝ) / 5863))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((9408 : ℝ) / 5863)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((9408 : ℝ) / 5863)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((9408 : ℚ) / 5863) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((784 : ℚ) / 451) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 41 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 41
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 41 ({3, 11, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 41 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((784 : ℚ) / 451) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 41 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({41} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({41} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 41 ≤ w20Kappa 7 ({41} : Finset ℕ) 41
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 41 ≤ D.factorization 41 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 41
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({41} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({41} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({41} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({41} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 41 ≤ w20Kappa 17 ({41} : Finset ℕ) 41
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 41 ≤ D.factorization 41 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 41
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({41} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 ({41} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({41} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((784 : ℚ) / 451) - w20Fprod (insert 41 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({41} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((784 : ℚ) / 451) - w20Fprod (insert 41 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({41} : Finset ℕ)))) ≤ (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((784 : ℚ) / 451) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0224
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((784 : ℝ) / 451) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((784 : ℚ) / 451) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((784 : ℝ) / 451))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((784 : ℝ) / 451)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((784 : ℝ) / 451)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((784 : ℚ) / 451) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have htD : (((896 : ℚ) / 559) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 43 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 43
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 43 ({3, 11, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 43 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((896 : ℚ) / 559) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 43 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({3, 43} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3, 43} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 43 ≤ w20Kappa 7 ({3, 43} : Finset ℕ) 43
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 43 ≤ D.factorization 43 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 43
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({3, 43} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3, 43} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({3, 43} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3, 43} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 43 ≤ w20Kappa 17 ({3, 43} : Finset ℕ) 43
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 43 ≤ D.factorization 43 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 43
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({3, 43} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 ({3, 43} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({3, 43} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((896 : ℚ) / 559) - w20Fprod (insert 43 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({3, 43} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((896 : ℚ) / 559) - w20Fprod (insert 43 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({3, 43} : Finset ℕ)))) ≤ (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((896 : ℚ) / 559) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0225
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((896 : ℝ) / 559) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((896 : ℚ) / 559) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((896 : ℝ) / 559))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((896 : ℝ) / 559)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((896 : ℝ) / 559)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((896 : ℚ) / 559) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((224 : ℚ) / 129) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 43 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 43
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 43 ({3, 11, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 43 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((224 : ℚ) / 129) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 43 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({43} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({43} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 43 ≤ w20Kappa 7 ({43} : Finset ℕ) 43
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 43 ≤ D.factorization 43 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 43
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({43} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({43} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({43} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({43} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 43 ≤ w20Kappa 17 ({43} : Finset ℕ) 43
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 43 ≤ D.factorization 43 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 43
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({43} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 ({43} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({43} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 129) - w20Fprod (insert 43 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({43} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 129) - w20Fprod (insert 43 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({43} : Finset ℕ)))) ≤ (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((224 : ℚ) / 129) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0226
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((224 : ℝ) / 129) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((224 : ℚ) / 129) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((224 : ℝ) / 129))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((224 : ℝ) / 129)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((224 : ℝ) / 129)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((224 : ℚ) / 129) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have htD : (((10752 : ℚ) / 6721) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 47 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 47
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 47 ({3, 11, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 47 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((10752 : ℚ) / 6721) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 47 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({3, 47} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3, 47} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 47 ≤ w20Kappa 7 ({3, 47} : Finset ℕ) 47
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 47 ≤ D.factorization 47 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 47
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({3, 47} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3, 47} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({3, 47} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3, 47} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 47 ≤ w20Kappa 17 ({3, 47} : Finset ℕ) 47
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 47 ≤ D.factorization 47 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 47
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({3, 47} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 ({3, 47} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({3, 47} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((10752 : ℚ) / 6721) - w20Fprod (insert 47 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({3, 47} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((10752 : ℚ) / 6721) - w20Fprod (insert 47 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({3, 47} : Finset ℕ)))) ≤ (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((10752 : ℚ) / 6721) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0227
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((10752 : ℝ) / 6721) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((10752 : ℚ) / 6721) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((10752 : ℝ) / 6721))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((10752 : ℝ) / 6721)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((10752 : ℝ) / 6721)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((10752 : ℚ) / 6721) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((896 : ℚ) / 517) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 47 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 47
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 47 ({3, 11, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 47 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((896 : ℚ) / 517) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 47 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({47} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({47} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 47 ≤ w20Kappa 7 ({47} : Finset ℕ) 47
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 47 ≤ D.factorization 47 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 47
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({47} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({47} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({47} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({47} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 47 ≤ w20Kappa 17 ({47} : Finset ℕ) 47
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 47 ≤ D.factorization 47 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 47
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({47} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 ({47} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({47} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((896 : ℚ) / 517) - w20Fprod (insert 47 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({47} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((896 : ℚ) / 517) - w20Fprod (insert 47 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({47} : Finset ℕ)))) ≤ (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((896 : ℚ) / 517) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0228
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((896 : ℝ) / 517) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((896 : ℚ) / 517) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((896 : ℝ) / 517))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((896 : ℝ) / 517)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((896 : ℝ) / 517)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((896 : ℚ) / 517) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have htD : (((12096 : ℚ) / 7579) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 53 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 53
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 53 ({3, 11, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 53 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((12096 : ℚ) / 7579) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 53 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({3, 53} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3, 53} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 53 ≤ w20Kappa 7 ({3, 53} : Finset ℕ) 53
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 53 ≤ D.factorization 53 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 53
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({3, 53} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3, 53} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({3, 53} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3, 53} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 53 ≤ w20Kappa 17 ({3, 53} : Finset ℕ) 53
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 53 ≤ D.factorization 53 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 53
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({3, 53} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 ({3, 53} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({3, 53} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((12096 : ℚ) / 7579) - w20Fprod (insert 53 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({3, 53} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((12096 : ℚ) / 7579) - w20Fprod (insert 53 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({3, 53} : Finset ℕ)))) ≤ (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((12096 : ℚ) / 7579) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0229
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((12096 : ℝ) / 7579) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((12096 : ℚ) / 7579) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((12096 : ℝ) / 7579))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((12096 : ℝ) / 7579)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((12096 : ℝ) / 7579)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((12096 : ℚ) / 7579) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((1008 : ℚ) / 583) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 53 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 53
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 53 ({3, 11, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 53 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((1008 : ℚ) / 583) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 53 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({53} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({53} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 53 ≤ w20Kappa 7 ({53} : Finset ℕ) 53
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 53 ≤ D.factorization 53 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 53
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({53} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({53} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({53} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({53} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 53 ≤ w20Kappa 17 ({53} : Finset ℕ) 53
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 53 ≤ D.factorization 53 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 53
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({53} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 ({53} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({53} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((1008 : ℚ) / 583) - w20Fprod (insert 53 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({53} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((1008 : ℚ) / 583) - w20Fprod (insert 53 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({53} : Finset ℕ)))) ≤ (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1008 : ℚ) / 583) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0230
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((1008 : ℝ) / 583) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((1008 : ℚ) / 583) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1008 : ℝ) / 583))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((1008 : ℝ) / 583)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1008 : ℝ) / 583)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1008 : ℚ) / 583) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have htD : (((13440 : ℚ) / 8437) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 59 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 59
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 59 ({3, 11, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 59 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((13440 : ℚ) / 8437) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 59 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({3, 59} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3, 59} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 59 ≤ w20Kappa 7 ({3, 59} : Finset ℕ) 59
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 59 ≤ D.factorization 59 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 59
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({3, 59} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3, 59} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({3, 59} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3, 59} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 59 ≤ w20Kappa 17 ({3, 59} : Finset ℕ) 59
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 59 ≤ D.factorization 59 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 59
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({3, 59} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 ({3, 59} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({3, 59} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((13440 : ℚ) / 8437) - w20Fprod (insert 59 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({3, 59} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((13440 : ℚ) / 8437) - w20Fprod (insert 59 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({3, 59} : Finset ℕ)))) ≤ (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((13440 : ℚ) / 8437) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0231
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((13440 : ℝ) / 8437) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((13440 : ℚ) / 8437) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((13440 : ℝ) / 8437))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((13440 : ℝ) / 8437)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((13440 : ℝ) / 8437)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((13440 : ℚ) / 8437) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((1120 : ℚ) / 649) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 59 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 59
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 59 ({3, 11, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 59 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((1120 : ℚ) / 649) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 59 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({59} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({59} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 59 ≤ w20Kappa 7 ({59} : Finset ℕ) 59
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 59 ≤ D.factorization 59 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 59
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({59} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({59} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({59} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({59} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 59 ≤ w20Kappa 17 ({59} : Finset ℕ) 59
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 59 ≤ D.factorization 59 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 59
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({59} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 ({59} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({59} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((1120 : ℚ) / 649) - w20Fprod (insert 59 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({59} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((1120 : ℚ) / 649) - w20Fprod (insert 59 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({59} : Finset ℕ)))) ≤ (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1120 : ℚ) / 649) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0232
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((1120 : ℝ) / 649) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((1120 : ℚ) / 649) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1120 : ℝ) / 649))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((1120 : ℝ) / 649)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1120 : ℝ) / 649)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1120 : ℚ) / 649) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have htD : (((13888 : ℚ) / 8723) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 61 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 61
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 61 ({3, 11, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 61 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((13888 : ℚ) / 8723) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 61 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({3, 61} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3, 61} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 61 ≤ w20Kappa 7 ({3, 61} : Finset ℕ) 61
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 61 ≤ D.factorization 61 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 61
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({3, 61} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3, 61} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({3, 61} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3, 61} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 61 ≤ w20Kappa 17 ({3, 61} : Finset ℕ) 61
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 61 ≤ D.factorization 61 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 61
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({3, 61} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 ({3, 61} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({3, 61} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((13888 : ℚ) / 8723) - w20Fprod (insert 61 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({3, 61} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((13888 : ℚ) / 8723) - w20Fprod (insert 61 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({3, 61} : Finset ℕ)))) ≤ (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((13888 : ℚ) / 8723) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0233
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((13888 : ℝ) / 8723) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((13888 : ℚ) / 8723) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((13888 : ℝ) / 8723))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((13888 : ℝ) / 8723)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((13888 : ℝ) / 8723)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((13888 : ℚ) / 8723) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((3472 : ℚ) / 2013) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 61 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 61
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 61 ({3, 11, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 61 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((3472 : ℚ) / 2013) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 61 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({61} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({61} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 61 ≤ w20Kappa 7 ({61} : Finset ℕ) 61
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 61 ≤ D.factorization 61 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 61
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({61} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({61} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({61} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({61} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 61 ≤ w20Kappa 17 ({61} : Finset ℕ) 61
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 61 ≤ D.factorization 61 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 61
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 17 ({61} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 ({61} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 17 ({61} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((3472 : ℚ) / 2013) - w20Fprod (insert 61 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({61} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (((3472 : ℚ) / 2013) - w20Fprod (insert 61 ({3, 11, 13} : Finset ℕ)) (w20Kappa s ({61} : Finset ℕ)))) ≤ (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((3472 : ℚ) / 2013) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0234
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((3472 : ℝ) / 2013) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((3472 : ℚ) / 2013) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((3472 : ℝ) / 2013))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((3472 : ℝ) / 2013)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((3472 : ℝ) / 2013)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((3472 : ℚ) / 2013) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]

set_option maxHeartbeats 6400000 in
theorem w19gapA_qd_19 {M q D D' : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({3, 11, 17} : Finset ℕ)) (hqmem : q ∈ w12QsA) :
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
  have hsuppD : D.primeFactors = insert q ({3, 11, 17} : Finset ℕ) := by
    rw [w20_suppD_qd hq hDeq hD'0 hDne, hS']
  have hbq : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ p : ℕ, p ≠ q → D.factorization p = D'.factorization p := by
    intro p hpq
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hpq h.symm), zero_add]
  have hqPV : q ∉ ({3, 7, 11, 13, 17} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsA] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 7, 11, 13, 17} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hsubD' : D'.primeFactors ⊆ ({3, 7, 11, 13, 17} : Finset ℕ) := by
    have h := Nat.primeFactors_mono hD'dvdM hMne
    rwa [w20_betaA_supp hβ hpmax hModd hM0] at h
  have hR0val : (7 * 13 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((7 * 13 : ℕ)).primeFactors = ({7, 13} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 7 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 13 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 7, 13, 91} ⊆ ((7 * 13 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (7 * 13 : ℕ) ∣ M / D' := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hD'dvdM) (Nat.pos_of_ne_zero hD'0)).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hD'dvdM]
    show ((7 * 13 : ℕ)).factorization p ≤ M.factorization p - D'.factorization p
    by_cases hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((7 * 13 : ℕ)).factorization 3 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((7 * 13 : ℕ)).factorization 7 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 7 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
        have h3 : 1 ≤ M.factorization 7 := (w20_betaA_min7 hβ)
        omega
      · have h1 : ((7 * 13 : ℕ)).factorization 11 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((7 * 13 : ℕ)).factorization 13 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 13 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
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
    rw [hsuppD] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h | h | h <;> first | (subst h; simp at hqPV) | norm_num at h
  have hR0dvdMq : (7 * 13 : ℕ) ∣ (M * q) / D := by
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
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  have hpart : ∀ c : ℕ, (∑ e ∈ D.divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
      (∑ e ∈ D.divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) = I D :=
    fun c => w20_sum_inv_split hD0 c
  have hfamQD : (D : ℚ) * (∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi (M * q) (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := (M * q)) (D := D) (R0 := (7 * 13 : ℕ)) (X := D) (mul_ne_zero hMne hq.ne_zero) hDne hDdvdMq hR0dvdMq (by norm_num) hdisj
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
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · by_cases hb3 : D.factorization 3 ≤ 1
    · have hb3eq' : D'.factorization 3 = 1 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have hb3eqD : D.factorization 3 = 1 := by
        rw [hexpD 3 (haqD 3 (by decide))]
        exact hb3eq'
      have htD : (((1728 : ℚ) / 935) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 5 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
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
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 5 ({3, 11, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 5 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((1728 : ℚ) / 935) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 5 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3, 5} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 5 ≤ w20Kappa 7 ({3, 5} : Finset ℕ) 5
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 5 ≤ D.factorization 5 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 5
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({3, 5} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3, 5} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3, 5} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3, 5} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 5 ≤ w20Kappa 13 ({3, 5} : Finset ℕ) 5
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 5 ≤ D.factorization 5 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 5
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({3, 5} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 ({3, 5} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({3, 5} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 935) - w20Fprod (insert 5 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 935) - w20Fprod (insert 5 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)))) ≤ (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1728 : ℚ) / 935) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0235
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((1728 : ℝ) / 935) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((1728 : ℚ) / 935) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1728 : ℝ) / 935))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((1728 : ℝ) / 935)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1728 : ℝ) / 935)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1728 : ℚ) / 935) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((1872 : ℚ) / 935) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 5 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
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
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 5 ({3, 11, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 5 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((1872 : ℚ) / 935) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      exfalso
      have h2 : (2 : ℚ) ≤ (((1872 : ℚ) / 935) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
  · by_cases hb3 : D.factorization 3 ≤ 1
    · have hb3eq' : D'.factorization 3 = 1 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have hb3eqD : D.factorization 3 = 1 := by
        rw [hexpD 3 (haqD 3 (by decide))]
        exact hb3eq'
      have htD : (((5760 : ℚ) / 3553) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 19 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 19
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 19 ({3, 11, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 19 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((5760 : ℚ) / 3553) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 19 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 19} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3, 19} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 19 ≤ w20Kappa 7 ({3, 19} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 19 ≤ D.factorization 19 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 19
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({3, 19} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3, 19} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3, 19} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3, 19} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 19 ≤ w20Kappa 13 ({3, 19} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 19 ≤ D.factorization 19 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 19
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({3, 19} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 ({3, 19} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({3, 19} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 3553) - w20Fprod (insert 19 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 19} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 3553) - w20Fprod (insert 19 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 19} : Finset ℕ)))) ≤ (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((5760 : ℚ) / 3553) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0236
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((5760 : ℝ) / 3553) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((5760 : ℚ) / 3553) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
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
          (Psi (M * 19) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((5760 : ℚ) / 3553) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((6240 : ℚ) / 3553) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 19 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 19
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 19 ({3, 11, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 19 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((6240 : ℚ) / 3553) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 19 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({19} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({19} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 19 ≤ w20Kappa 7 ({19} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 19 ≤ D.factorization 19 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 19
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({19} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({19} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({19} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({19} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 19 ≤ w20Kappa 13 ({19} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 19 ≤ D.factorization 19 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 19
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({19} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 ({19} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({19} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((6240 : ℚ) / 3553) - w20Fprod (insert 19 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({19} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((6240 : ℚ) / 3553) - w20Fprod (insert 19 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({19} : Finset ℕ)))) ≤ (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((6240 : ℚ) / 3553) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0237
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((6240 : ℝ) / 3553) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((6240 : ℚ) / 3553) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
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
          (Psi (M * 19) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((6240 : ℚ) / 3553) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have htD : (((6912 : ℚ) / 4301) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 23 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 23
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 23 ({3, 11, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 23 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((6912 : ℚ) / 4301) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 23 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 23} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3, 23} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 23 ≤ w20Kappa 7 ({3, 23} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 23 ≤ D.factorization 23 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 23
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({3, 23} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3, 23} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3, 23} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3, 23} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 23 ≤ w20Kappa 13 ({3, 23} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 23 ≤ D.factorization 23 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 23
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({3, 23} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 ({3, 23} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({3, 23} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((6912 : ℚ) / 4301) - w20Fprod (insert 23 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 23} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((6912 : ℚ) / 4301) - w20Fprod (insert 23 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 23} : Finset ℕ)))) ≤ (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((6912 : ℚ) / 4301) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0238
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((6912 : ℝ) / 4301) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((6912 : ℚ) / 4301) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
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
          (Psi (M * 23) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((6912 : ℚ) / 4301) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((7488 : ℚ) / 4301) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 23 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 23
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 23 ({3, 11, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 23 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((7488 : ℚ) / 4301) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 23 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({23} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({23} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 23 ≤ w20Kappa 7 ({23} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 23 ≤ D.factorization 23 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 23
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({23} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({23} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({23} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({23} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 23 ≤ w20Kappa 13 ({23} : Finset ℕ) 23
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 23 ≤ D.factorization 23 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 23
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({23} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 ({23} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({23} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((7488 : ℚ) / 4301) - w20Fprod (insert 23 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({23} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((7488 : ℚ) / 4301) - w20Fprod (insert 23 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({23} : Finset ℕ)))) ≤ (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((7488 : ℚ) / 4301) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0239
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((7488 : ℝ) / 4301) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((7488 : ℚ) / 4301) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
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
          (Psi (M * 23) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((7488 : ℚ) / 4301) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have htD : (((8640 : ℚ) / 5423) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 29 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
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
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 29 ({3, 11, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 29 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((8640 : ℚ) / 5423) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 29 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3, 29} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 29 ≤ w20Kappa 7 ({3, 29} : Finset ℕ) 29
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 29 ≤ D.factorization 29 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 29
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({3, 29} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3, 29} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3, 29} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3, 29} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 29 ≤ w20Kappa 13 ({3, 29} : Finset ℕ) 29
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 29 ≤ D.factorization 29 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 29
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({3, 29} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 ({3, 29} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({3, 29} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((8640 : ℚ) / 5423) - w20Fprod (insert 29 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((8640 : ℚ) / 5423) - w20Fprod (insert 29 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)))) ≤ (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((8640 : ℚ) / 5423) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0240
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((8640 : ℝ) / 5423) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((8640 : ℚ) / 5423) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((8640 : ℝ) / 5423))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((8640 : ℝ) / 5423)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((8640 : ℝ) / 5423)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((8640 : ℚ) / 5423) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((9360 : ℚ) / 5423) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 29 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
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
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 29 ({3, 11, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 29 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((9360 : ℚ) / 5423) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 29 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({29} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 29 ≤ w20Kappa 7 ({29} : Finset ℕ) 29
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 29 ≤ D.factorization 29 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 29
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({29} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({29} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({29} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({29} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 29 ≤ w20Kappa 13 ({29} : Finset ℕ) 29
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 29 ≤ D.factorization 29 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 29
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({29} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 ({29} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({29} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((9360 : ℚ) / 5423) - w20Fprod (insert 29 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((9360 : ℚ) / 5423) - w20Fprod (insert 29 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)))) ≤ (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((9360 : ℚ) / 5423) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0241
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((9360 : ℝ) / 5423) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((9360 : ℚ) / 5423) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((9360 : ℝ) / 5423))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((9360 : ℝ) / 5423)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((9360 : ℝ) / 5423)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((9360 : ℚ) / 5423) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have htD : (((9216 : ℚ) / 5797) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 31 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 31
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 31 ({3, 11, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 31 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((9216 : ℚ) / 5797) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 31 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 31} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3, 31} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 31 ≤ w20Kappa 7 ({3, 31} : Finset ℕ) 31
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 31 ≤ D.factorization 31 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 31
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({3, 31} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3, 31} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3, 31} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3, 31} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 31 ≤ w20Kappa 13 ({3, 31} : Finset ℕ) 31
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 31 ≤ D.factorization 31 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 31
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({3, 31} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 ({3, 31} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({3, 31} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((9216 : ℚ) / 5797) - w20Fprod (insert 31 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 31} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((9216 : ℚ) / 5797) - w20Fprod (insert 31 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 31} : Finset ℕ)))) ≤ (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((9216 : ℚ) / 5797) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0242
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((9216 : ℝ) / 5797) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((9216 : ℚ) / 5797) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((9216 : ℝ) / 5797))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((9216 : ℝ) / 5797)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((9216 : ℝ) / 5797)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((9216 : ℚ) / 5797) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((9984 : ℚ) / 5797) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 31 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 31
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 31 ({3, 11, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 31 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((9984 : ℚ) / 5797) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 31 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({31} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({31} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 31 ≤ w20Kappa 7 ({31} : Finset ℕ) 31
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 31 ≤ D.factorization 31 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 31
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({31} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({31} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({31} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({31} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 31 ≤ w20Kappa 13 ({31} : Finset ℕ) 31
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 31 ≤ D.factorization 31 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 31
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({31} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 ({31} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({31} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((9984 : ℚ) / 5797) - w20Fprod (insert 31 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({31} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((9984 : ℚ) / 5797) - w20Fprod (insert 31 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({31} : Finset ℕ)))) ≤ (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((9984 : ℚ) / 5797) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0243
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((9984 : ℝ) / 5797) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((9984 : ℚ) / 5797) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((9984 : ℝ) / 5797))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((9984 : ℝ) / 5797)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((9984 : ℝ) / 5797)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((9984 : ℚ) / 5797) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have htD : (((10944 : ℚ) / 6919) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 37 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 37
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 37 ({3, 11, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 37 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((10944 : ℚ) / 6919) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 37 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 37} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3, 37} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 37 ≤ w20Kappa 7 ({3, 37} : Finset ℕ) 37
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 37 ≤ D.factorization 37 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 37
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({3, 37} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3, 37} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3, 37} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3, 37} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 37 ≤ w20Kappa 13 ({3, 37} : Finset ℕ) 37
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 37 ≤ D.factorization 37 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 37
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({3, 37} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 ({3, 37} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({3, 37} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((10944 : ℚ) / 6919) - w20Fprod (insert 37 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 37} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((10944 : ℚ) / 6919) - w20Fprod (insert 37 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 37} : Finset ℕ)))) ≤ (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((10944 : ℚ) / 6919) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0244
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((10944 : ℝ) / 6919) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((10944 : ℚ) / 6919) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((10944 : ℝ) / 6919))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((10944 : ℝ) / 6919)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((10944 : ℝ) / 6919)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((10944 : ℚ) / 6919) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((11856 : ℚ) / 6919) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 37 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 37
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 37 ({3, 11, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 37 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((11856 : ℚ) / 6919) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 37 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({37} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({37} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 37 ≤ w20Kappa 7 ({37} : Finset ℕ) 37
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 37 ≤ D.factorization 37 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 37
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({37} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({37} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({37} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({37} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 37 ≤ w20Kappa 13 ({37} : Finset ℕ) 37
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 37 ≤ D.factorization 37 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 37
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({37} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 ({37} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({37} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((11856 : ℚ) / 6919) - w20Fprod (insert 37 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({37} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((11856 : ℚ) / 6919) - w20Fprod (insert 37 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({37} : Finset ℕ)))) ≤ (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((11856 : ℚ) / 6919) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0245
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((11856 : ℝ) / 6919) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((11856 : ℚ) / 6919) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((11856 : ℝ) / 6919))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((11856 : ℝ) / 6919)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((11856 : ℝ) / 6919)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((11856 : ℚ) / 6919) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have htD : (((12096 : ℚ) / 7667) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 41 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 41
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 41 ({3, 11, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 41 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((12096 : ℚ) / 7667) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 41 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 41} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3, 41} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 41 ≤ w20Kappa 7 ({3, 41} : Finset ℕ) 41
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 41 ≤ D.factorization 41 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 41
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({3, 41} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3, 41} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3, 41} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3, 41} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 41 ≤ w20Kappa 13 ({3, 41} : Finset ℕ) 41
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 41 ≤ D.factorization 41 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 41
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({3, 41} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 ({3, 41} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({3, 41} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((12096 : ℚ) / 7667) - w20Fprod (insert 41 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 41} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((12096 : ℚ) / 7667) - w20Fprod (insert 41 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 41} : Finset ℕ)))) ≤ (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((12096 : ℚ) / 7667) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0246
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((12096 : ℝ) / 7667) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((12096 : ℚ) / 7667) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((12096 : ℝ) / 7667))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((12096 : ℝ) / 7667)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((12096 : ℝ) / 7667)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((12096 : ℚ) / 7667) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((13104 : ℚ) / 7667) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 41 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 41
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 41 ({3, 11, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 41 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((13104 : ℚ) / 7667) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 41 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({41} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({41} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 41 ≤ w20Kappa 7 ({41} : Finset ℕ) 41
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 41 ≤ D.factorization 41 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 41
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({41} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({41} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({41} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({41} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 41 ≤ w20Kappa 13 ({41} : Finset ℕ) 41
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 41 ≤ D.factorization 41 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 41
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({41} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 ({41} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({41} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((13104 : ℚ) / 7667) - w20Fprod (insert 41 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({41} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((13104 : ℚ) / 7667) - w20Fprod (insert 41 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({41} : Finset ℕ)))) ≤ (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((13104 : ℚ) / 7667) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0247
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((13104 : ℝ) / 7667) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((13104 : ℚ) / 7667) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((13104 : ℝ) / 7667))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((13104 : ℝ) / 7667)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((13104 : ℝ) / 7667)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((13104 : ℚ) / 7667) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have htD : (((1152 : ℚ) / 731) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 43 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 43
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 43 ({3, 11, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 43 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((1152 : ℚ) / 731) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 43 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 43} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3, 43} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 43 ≤ w20Kappa 7 ({3, 43} : Finset ℕ) 43
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 43 ≤ D.factorization 43 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 43
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({3, 43} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3, 43} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3, 43} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3, 43} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 43 ≤ w20Kappa 13 ({3, 43} : Finset ℕ) 43
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 43 ≤ D.factorization 43 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 43
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({3, 43} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 ({3, 43} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({3, 43} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((1152 : ℚ) / 731) - w20Fprod (insert 43 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 43} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((1152 : ℚ) / 731) - w20Fprod (insert 43 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 43} : Finset ℕ)))) ≤ (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1152 : ℚ) / 731) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0248
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((1152 : ℝ) / 731) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((1152 : ℚ) / 731) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1152 : ℝ) / 731))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((1152 : ℝ) / 731)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1152 : ℝ) / 731)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1152 : ℚ) / 731) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((1248 : ℚ) / 731) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 43 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 43
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 43 ({3, 11, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 43 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((1248 : ℚ) / 731) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 43 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({43} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({43} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 43 ≤ w20Kappa 7 ({43} : Finset ℕ) 43
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 43 ≤ D.factorization 43 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 43
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({43} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({43} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({43} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({43} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 43 ≤ w20Kappa 13 ({43} : Finset ℕ) 43
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 43 ≤ D.factorization 43 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 43
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({43} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 ({43} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({43} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((1248 : ℚ) / 731) - w20Fprod (insert 43 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({43} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((1248 : ℚ) / 731) - w20Fprod (insert 43 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({43} : Finset ℕ)))) ≤ (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1248 : ℚ) / 731) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0249
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((1248 : ℝ) / 731) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((1248 : ℚ) / 731) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1248 : ℝ) / 731))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((1248 : ℝ) / 731)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1248 : ℝ) / 731)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1248 : ℚ) / 731) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have htD : (((13824 : ℚ) / 8789) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 47 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 47
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 47 ({3, 11, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 47 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((13824 : ℚ) / 8789) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 47 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 47} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3, 47} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 47 ≤ w20Kappa 7 ({3, 47} : Finset ℕ) 47
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 47 ≤ D.factorization 47 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 47
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({3, 47} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3, 47} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3, 47} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3, 47} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 47 ≤ w20Kappa 13 ({3, 47} : Finset ℕ) 47
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 47 ≤ D.factorization 47 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 47
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({3, 47} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 ({3, 47} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({3, 47} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((13824 : ℚ) / 8789) - w20Fprod (insert 47 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 47} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((13824 : ℚ) / 8789) - w20Fprod (insert 47 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 47} : Finset ℕ)))) ≤ (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((13824 : ℚ) / 8789) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0250
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((13824 : ℝ) / 8789) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((13824 : ℚ) / 8789) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((13824 : ℝ) / 8789))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((13824 : ℝ) / 8789)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((13824 : ℝ) / 8789)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((13824 : ℚ) / 8789) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((14976 : ℚ) / 8789) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 47 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 47
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 47 ({3, 11, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 47 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((14976 : ℚ) / 8789) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 47 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({47} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({47} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 47 ≤ w20Kappa 7 ({47} : Finset ℕ) 47
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 47 ≤ D.factorization 47 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 47
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({47} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({47} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({47} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({47} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 47 ≤ w20Kappa 13 ({47} : Finset ℕ) 47
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 47 ≤ D.factorization 47 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 47
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({47} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 ({47} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({47} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((14976 : ℚ) / 8789) - w20Fprod (insert 47 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({47} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((14976 : ℚ) / 8789) - w20Fprod (insert 47 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({47} : Finset ℕ)))) ≤ (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((14976 : ℚ) / 8789) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0251
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((14976 : ℝ) / 8789) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((14976 : ℚ) / 8789) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((14976 : ℝ) / 8789))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((14976 : ℝ) / 8789)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((14976 : ℝ) / 8789)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((14976 : ℚ) / 8789) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have htD : (((15552 : ℚ) / 9911) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 53 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 53
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 53 ({3, 11, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 53 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((15552 : ℚ) / 9911) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 53 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 53} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3, 53} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 53 ≤ w20Kappa 7 ({3, 53} : Finset ℕ) 53
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 53 ≤ D.factorization 53 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 53
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({3, 53} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3, 53} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3, 53} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3, 53} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 53 ≤ w20Kappa 13 ({3, 53} : Finset ℕ) 53
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 53 ≤ D.factorization 53 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 53
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({3, 53} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 ({3, 53} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({3, 53} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((15552 : ℚ) / 9911) - w20Fprod (insert 53 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 53} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((15552 : ℚ) / 9911) - w20Fprod (insert 53 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 53} : Finset ℕ)))) ≤ (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((15552 : ℚ) / 9911) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0252
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((15552 : ℝ) / 9911) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((15552 : ℚ) / 9911) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((15552 : ℝ) / 9911))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((15552 : ℝ) / 9911)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((15552 : ℝ) / 9911)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((15552 : ℚ) / 9911) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((16848 : ℚ) / 9911) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 53 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 53
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 53 ({3, 11, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 53 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((16848 : ℚ) / 9911) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 53 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({53} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({53} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 53 ≤ w20Kappa 7 ({53} : Finset ℕ) 53
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 53 ≤ D.factorization 53 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 53
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({53} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({53} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({53} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({53} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 53 ≤ w20Kappa 13 ({53} : Finset ℕ) 53
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 53 ≤ D.factorization 53 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 53
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({53} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 ({53} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({53} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((16848 : ℚ) / 9911) - w20Fprod (insert 53 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({53} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((16848 : ℚ) / 9911) - w20Fprod (insert 53 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({53} : Finset ℕ)))) ≤ (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((16848 : ℚ) / 9911) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0253
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((16848 : ℝ) / 9911) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((16848 : ℚ) / 9911) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((16848 : ℝ) / 9911))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((16848 : ℝ) / 9911)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((16848 : ℝ) / 9911)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((16848 : ℚ) / 9911) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have htD : (((17280 : ℚ) / 11033) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 59 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 59
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 59 ({3, 11, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 59 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((17280 : ℚ) / 11033) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 59 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 59} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3, 59} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 59 ≤ w20Kappa 7 ({3, 59} : Finset ℕ) 59
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 59 ≤ D.factorization 59 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 59
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({3, 59} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3, 59} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3, 59} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3, 59} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 59 ≤ w20Kappa 13 ({3, 59} : Finset ℕ) 59
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 59 ≤ D.factorization 59 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 59
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({3, 59} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 ({3, 59} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({3, 59} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((17280 : ℚ) / 11033) - w20Fprod (insert 59 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 59} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((17280 : ℚ) / 11033) - w20Fprod (insert 59 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 59} : Finset ℕ)))) ≤ (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((17280 : ℚ) / 11033) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0254
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((17280 : ℝ) / 11033) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((17280 : ℚ) / 11033) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((17280 : ℝ) / 11033))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((17280 : ℝ) / 11033)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((17280 : ℝ) / 11033)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((17280 : ℚ) / 11033) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((18720 : ℚ) / 11033) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 59 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 59
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 59 ({3, 11, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 59 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((18720 : ℚ) / 11033) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 59 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({59} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({59} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 59 ≤ w20Kappa 7 ({59} : Finset ℕ) 59
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 59 ≤ D.factorization 59 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 59
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({59} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({59} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({59} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({59} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 59 ≤ w20Kappa 13 ({59} : Finset ℕ) 59
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 59 ≤ D.factorization 59 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 59
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({59} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 ({59} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({59} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((18720 : ℚ) / 11033) - w20Fprod (insert 59 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({59} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((18720 : ℚ) / 11033) - w20Fprod (insert 59 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({59} : Finset ℕ)))) ≤ (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((18720 : ℚ) / 11033) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0255
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((18720 : ℝ) / 11033) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((18720 : ℚ) / 11033) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((18720 : ℝ) / 11033))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((18720 : ℝ) / 11033)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((18720 : ℝ) / 11033)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((18720 : ℚ) / 11033) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have htD : (((17856 : ℚ) / 11407) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 61 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 61
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 61 ({3, 11, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 61 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((17856 : ℚ) / 11407) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 61 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 61} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3, 61} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 61 ≤ w20Kappa 7 ({3, 61} : Finset ℕ) 61
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 61 ≤ D.factorization 61 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 61
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({3, 61} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({3, 61} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3, 61} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3, 61} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 61 ≤ w20Kappa 13 ({3, 61} : Finset ℕ) 61
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 61 ≤ D.factorization 61 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 61
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({3, 61} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 ({3, 61} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({3, 61} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((17856 : ℚ) / 11407) - w20Fprod (insert 61 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 61} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((17856 : ℚ) / 11407) - w20Fprod (insert 61 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 61} : Finset ℕ)))) ≤ (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((17856 : ℚ) / 11407) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0256
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((17856 : ℝ) / 11407) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((17856 : ℚ) / 11407) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((17856 : ℝ) / 11407))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((17856 : ℝ) / 11407)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((17856 : ℝ) / 11407)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((17856 : ℚ) / 11407) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((19344 : ℚ) / 11407) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 61 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 61
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 61 ({3, 11, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 61 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((19344 : ℚ) / 11407) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 61 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({61} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({61} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 61 ≤ w20Kappa 7 ({61} : Finset ℕ) 61
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 61 ≤ D.factorization 61 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 61
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({61} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({61} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({61} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({61} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · show e.factorization 61 ≤ w20Kappa 13 ({61} : Finset ℕ) 61
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 61 ≤ D.factorization 61 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 61
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({61} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 ({61} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 13 ({61} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((19344 : ℚ) / 11407) - w20Fprod (insert 61 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({61} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (((19344 : ℚ) / 11407) - w20Fprod (insert 61 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({61} : Finset ℕ)))) ≤ (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((19344 : ℚ) / 11407) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0257
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((19344 : ℝ) / 11407) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((19344 : ℚ) / 11407) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((19344 : ℝ) / 11407))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((19344 : ℝ) / 11407)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((19344 : ℝ) / 11407)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((19344 : ℚ) / 11407) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]

end Erdos470
