import Erdos470.StepCost53h0
import Erdos470.StepCost53h2
import Mathlib.Tactic

namespace Erdos470





open Finset

set_option maxHeartbeats 6400000 in
theorem w19gapA_qd_28 {M q D D' : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({3, 11, 13, 17} : Finset ℕ)) (hqmem : q ∈ w12QsA) :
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
  have hsuppD : D.primeFactors = insert q ({3, 11, 13, 17} : Finset ℕ) := by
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
  have hR0val : (7 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((7 : ℕ)).primeFactors = ({7} : Finset ℕ) := by rw [Nat.Prime.primeFactors (show Nat.Prime 7 by norm_num)]
  have hDivList : {1, 7} ⊆ ((7 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (7 : ℕ) ∣ M / D' := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hD'dvdM) (Nat.pos_of_ne_zero hD'0)).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hD'dvdM]
    show ((7 : ℕ)).factorization p ≤ M.factorization p - D'.factorization p
    by_cases hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((7 : ℕ)).factorization 3 = 0 := by rw [Nat.Prime.factorization (show Nat.Prime 7 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((7 : ℕ)).factorization 7 = 1 := by rw [Nat.Prime.factorization (show Nat.Prime 7 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 7 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
        have h3 : 1 ≤ M.factorization 7 := (w20_betaA_min7 hβ)
        omega
      · have h1 : ((7 : ℕ)).factorization 11 = 0 := by rw [Nat.Prime.factorization (show Nat.Prime 7 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((7 : ℕ)).factorization 13 = 0 := by rw [Nat.Prime.factorization (show Nat.Prime 7 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((7 : ℕ)).factorization 17 = 0 := by rw [Nat.Prime.factorization (show Nat.Prime 7 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp7 : p ≠ 7 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp13 : p ≠ 13 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((7 : ℕ)).factorization p = 0 := by rw [Nat.Prime.factorization (show Nat.Prime 7 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp7, hp11, hp13, hp17]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (7 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((7 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
    rw [hR0pf] at h1
    have h2 : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpD, hDne⟩
    rw [hsuppD] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl <;> rcases h2 with h | h | h | h | h <;> first | (subst h; simp at hqPV) | norm_num at h
  have hR0dvdMq : (7 : ℕ) ∣ (M * q) / D := by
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
  have hfamQD : (D : ℚ) * (∑ s ∈ ((7 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi (M * q) (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := (M * q)) (D := D) (R0 := (7 : ℕ)) (X := D) (mul_ne_zero hMne hq.ne_zero) hDne hDdvdMq hR0dvdMq (by norm_num) hdisj
    have h2 : (∑ s ∈ ((7 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((7 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((7 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((7 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((7 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((7 : ℕ)).divisors, (s : ℚ) *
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
      have htD : (((24192 : ℚ) / 12155) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 5 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) (by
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
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 5 ({3, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 5 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((24192 : ℚ) / 12155) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 5 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3, 5} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3, 5} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((24192 : ℚ) / 12155) - w20Fprod (insert 5 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((24192 : ℚ) / 12155) - w20Fprod (insert 5 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)))) ≤ (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((24192 : ℚ) / 12155) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0391
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((24192 : ℝ) / 12155) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((24192 : ℚ) / 12155) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((24192 : ℝ) / 12155))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((24192 : ℝ) / 12155)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((24192 : ℝ) / 12155)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((24192 : ℚ) / 12155) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((2016 : ℚ) / 935) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 5 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) (by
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
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 5 ({3, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 5 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((2016 : ℚ) / 935) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      exfalso
      have h2 : (2 : ℚ) ≤ (((2016 : ℚ) / 935) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
  · by_cases hb3 : D.factorization 3 ≤ 1
    · have hb3eq' : D'.factorization 3 = 1 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have hb3eqD : D.factorization 3 = 1 := by
        rw [hexpD 3 (haqD 3 (by decide))]
        exact hb3eq'
      have htD : (((80640 : ℚ) / 46189) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 19 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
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
            exact hf13
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 19 ({3, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 19 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((80640 : ℚ) / 46189) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 19 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({3, 19} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3, 19} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3, 19} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((80640 : ℚ) / 46189) - w20Fprod (insert 19 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({3, 19} : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((80640 : ℚ) / 46189) - w20Fprod (insert 19 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({3, 19} : Finset ℕ)))) ≤ (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((80640 : ℚ) / 46189) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0392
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
          (Psi (M * 19) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((80640 : ℚ) / 46189) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((6720 : ℚ) / 3553) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 19 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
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
            exact hf13
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 19 ({3, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 19 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((6720 : ℚ) / 3553) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 19 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({19} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({19} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({19} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((6720 : ℚ) / 3553) - w20Fprod (insert 19 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({19} : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((6720 : ℚ) / 3553) - w20Fprod (insert 19 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({19} : Finset ℕ)))) ≤ (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((6720 : ℚ) / 3553) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0393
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
          (Psi (M * 19) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((6720 : ℚ) / 3553) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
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
      have htD : (((96768 : ℚ) / 55913) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 23 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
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
            exact hf13
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 23 ({3, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 23 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((96768 : ℚ) / 55913) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 23 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({3, 23} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3, 23} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3, 23} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((96768 : ℚ) / 55913) - w20Fprod (insert 23 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({3, 23} : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((96768 : ℚ) / 55913) - w20Fprod (insert 23 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({3, 23} : Finset ℕ)))) ≤ (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((96768 : ℚ) / 55913) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0394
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
          (Psi (M * 23) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((96768 : ℚ) / 55913) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((8064 : ℚ) / 4301) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 23 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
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
            exact hf13
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 23 ({3, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 23 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((8064 : ℚ) / 4301) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 23 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({23} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({23} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({23} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((8064 : ℚ) / 4301) - w20Fprod (insert 23 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({23} : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((8064 : ℚ) / 4301) - w20Fprod (insert 23 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({23} : Finset ℕ)))) ≤ (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((8064 : ℚ) / 4301) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0395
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
          (Psi (M * 23) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((8064 : ℚ) / 4301) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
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
      have htD : (((120960 : ℚ) / 70499) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 29 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) (by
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
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 29 ({3, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 29 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((120960 : ℚ) / 70499) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 29 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3, 29} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3, 29} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((120960 : ℚ) / 70499) - w20Fprod (insert 29 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((120960 : ℚ) / 70499) - w20Fprod (insert 29 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)))) ≤ (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((120960 : ℚ) / 70499) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0396
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((120960 : ℝ) / 70499) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((120960 : ℚ) / 70499) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((120960 : ℝ) / 70499))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((120960 : ℝ) / 70499)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((120960 : ℝ) / 70499)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((120960 : ℚ) / 70499) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((10080 : ℚ) / 5423) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 29 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) (by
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
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 29 ({3, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 29 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((10080 : ℚ) / 5423) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 29 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({29} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({29} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((10080 : ℚ) / 5423) - w20Fprod (insert 29 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((10080 : ℚ) / 5423) - w20Fprod (insert 29 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)))) ≤ (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((10080 : ℚ) / 5423) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0397
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((10080 : ℝ) / 5423) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((10080 : ℚ) / 5423) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((10080 : ℝ) / 5423))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((10080 : ℝ) / 5423)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((10080 : ℝ) / 5423)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((10080 : ℚ) / 5423) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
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
      have htD : (((129024 : ℚ) / 75361) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 31 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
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
            exact hf13
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 31 ({3, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 31 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((129024 : ℚ) / 75361) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 31 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({3, 31} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3, 31} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3, 31} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((129024 : ℚ) / 75361) - w20Fprod (insert 31 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({3, 31} : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((129024 : ℚ) / 75361) - w20Fprod (insert 31 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({3, 31} : Finset ℕ)))) ≤ (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((129024 : ℚ) / 75361) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0398
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((129024 : ℝ) / 75361) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((129024 : ℚ) / 75361) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((129024 : ℝ) / 75361))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((129024 : ℝ) / 75361)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((129024 : ℝ) / 75361)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((129024 : ℚ) / 75361) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((10752 : ℚ) / 5797) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 31 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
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
            exact hf13
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 31 ({3, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 31 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((10752 : ℚ) / 5797) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 31 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({31} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({31} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({31} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((10752 : ℚ) / 5797) - w20Fprod (insert 31 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({31} : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((10752 : ℚ) / 5797) - w20Fprod (insert 31 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({31} : Finset ℕ)))) ≤ (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((10752 : ℚ) / 5797) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0399
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((10752 : ℝ) / 5797) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((10752 : ℚ) / 5797) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((10752 : ℝ) / 5797))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((10752 : ℝ) / 5797)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((10752 : ℝ) / 5797)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((10752 : ℚ) / 5797) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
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
      have htD : (((153216 : ℚ) / 89947) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 37 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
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
            exact hf13
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 37 ({3, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 37 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((153216 : ℚ) / 89947) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 37 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({3, 37} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3, 37} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3, 37} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((153216 : ℚ) / 89947) - w20Fprod (insert 37 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({3, 37} : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((153216 : ℚ) / 89947) - w20Fprod (insert 37 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({3, 37} : Finset ℕ)))) ≤ (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((153216 : ℚ) / 89947) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0400
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((153216 : ℝ) / 89947) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((153216 : ℚ) / 89947) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((153216 : ℝ) / 89947))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((153216 : ℝ) / 89947)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((153216 : ℝ) / 89947)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((153216 : ℚ) / 89947) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((12768 : ℚ) / 6919) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 37 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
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
            exact hf13
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 37 ({3, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 37 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((12768 : ℚ) / 6919) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 37 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({37} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({37} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({37} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((12768 : ℚ) / 6919) - w20Fprod (insert 37 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({37} : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((12768 : ℚ) / 6919) - w20Fprod (insert 37 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({37} : Finset ℕ)))) ≤ (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((12768 : ℚ) / 6919) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0401
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((12768 : ℝ) / 6919) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((12768 : ℚ) / 6919) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((12768 : ℝ) / 6919))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((12768 : ℝ) / 6919)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((12768 : ℝ) / 6919)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((12768 : ℚ) / 6919) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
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
      have htD : (((169344 : ℚ) / 99671) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 41 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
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
            exact hf13
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 41 ({3, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 41 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((169344 : ℚ) / 99671) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 41 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({3, 41} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3, 41} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3, 41} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((169344 : ℚ) / 99671) - w20Fprod (insert 41 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({3, 41} : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((169344 : ℚ) / 99671) - w20Fprod (insert 41 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({3, 41} : Finset ℕ)))) ≤ (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((169344 : ℚ) / 99671) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0402
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((169344 : ℝ) / 99671) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((169344 : ℚ) / 99671) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((169344 : ℝ) / 99671))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((169344 : ℝ) / 99671)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((169344 : ℝ) / 99671)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((169344 : ℚ) / 99671) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((14112 : ℚ) / 7667) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 41 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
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
            exact hf13
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 41 ({3, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 41 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((14112 : ℚ) / 7667) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 41 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({41} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({41} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({41} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((14112 : ℚ) / 7667) - w20Fprod (insert 41 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({41} : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((14112 : ℚ) / 7667) - w20Fprod (insert 41 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({41} : Finset ℕ)))) ≤ (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((14112 : ℚ) / 7667) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0403
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((14112 : ℝ) / 7667) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((14112 : ℚ) / 7667) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((14112 : ℝ) / 7667))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((14112 : ℝ) / 7667)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((14112 : ℝ) / 7667)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((14112 : ℚ) / 7667) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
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
      have htD : (((16128 : ℚ) / 9503) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 43 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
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
            exact hf13
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 43 ({3, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 43 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((16128 : ℚ) / 9503) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 43 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({3, 43} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3, 43} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3, 43} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((16128 : ℚ) / 9503) - w20Fprod (insert 43 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({3, 43} : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((16128 : ℚ) / 9503) - w20Fprod (insert 43 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({3, 43} : Finset ℕ)))) ≤ (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((16128 : ℚ) / 9503) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0404
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((16128 : ℝ) / 9503) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((16128 : ℚ) / 9503) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((16128 : ℝ) / 9503))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((16128 : ℝ) / 9503)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((16128 : ℝ) / 9503)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((16128 : ℚ) / 9503) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((1344 : ℚ) / 731) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 43 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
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
            exact hf13
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 43 ({3, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 43 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((1344 : ℚ) / 731) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 43 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({43} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({43} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({43} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((1344 : ℚ) / 731) - w20Fprod (insert 43 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({43} : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((1344 : ℚ) / 731) - w20Fprod (insert 43 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({43} : Finset ℕ)))) ≤ (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1344 : ℚ) / 731) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0405
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((1344 : ℝ) / 731) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((1344 : ℚ) / 731) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1344 : ℝ) / 731))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((1344 : ℝ) / 731)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1344 : ℝ) / 731)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1344 : ℚ) / 731) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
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
      have htD : (((193536 : ℚ) / 114257) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 47 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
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
            exact hf13
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 47 ({3, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 47 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((193536 : ℚ) / 114257) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 47 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({3, 47} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3, 47} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3, 47} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((193536 : ℚ) / 114257) - w20Fprod (insert 47 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({3, 47} : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((193536 : ℚ) / 114257) - w20Fprod (insert 47 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({3, 47} : Finset ℕ)))) ≤ (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((193536 : ℚ) / 114257) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0406
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((193536 : ℝ) / 114257) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((193536 : ℚ) / 114257) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((193536 : ℝ) / 114257))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((193536 : ℝ) / 114257)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((193536 : ℝ) / 114257)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((193536 : ℚ) / 114257) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((16128 : ℚ) / 8789) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 47 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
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
            exact hf13
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 47 ({3, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 47 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((16128 : ℚ) / 8789) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 47 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({47} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({47} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({47} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((16128 : ℚ) / 8789) - w20Fprod (insert 47 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({47} : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((16128 : ℚ) / 8789) - w20Fprod (insert 47 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({47} : Finset ℕ)))) ≤ (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((16128 : ℚ) / 8789) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0407
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((16128 : ℝ) / 8789) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((16128 : ℚ) / 8789) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((16128 : ℝ) / 8789))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((16128 : ℝ) / 8789)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((16128 : ℝ) / 8789)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((16128 : ℚ) / 8789) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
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
      have htD : (((217728 : ℚ) / 128843) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 53 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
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
            exact hf13
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 53 ({3, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 53 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((217728 : ℚ) / 128843) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 53 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({3, 53} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3, 53} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3, 53} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((217728 : ℚ) / 128843) - w20Fprod (insert 53 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({3, 53} : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((217728 : ℚ) / 128843) - w20Fprod (insert 53 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({3, 53} : Finset ℕ)))) ≤ (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((217728 : ℚ) / 128843) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0408
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((217728 : ℝ) / 128843) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((217728 : ℚ) / 128843) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((217728 : ℝ) / 128843))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((217728 : ℝ) / 128843)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((217728 : ℝ) / 128843)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((217728 : ℚ) / 128843) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((18144 : ℚ) / 9911) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 53 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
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
            exact hf13
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 53 ({3, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 53 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((18144 : ℚ) / 9911) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 53 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({53} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({53} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({53} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((18144 : ℚ) / 9911) - w20Fprod (insert 53 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({53} : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((18144 : ℚ) / 9911) - w20Fprod (insert 53 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({53} : Finset ℕ)))) ≤ (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((18144 : ℚ) / 9911) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0409
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((18144 : ℝ) / 9911) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((18144 : ℚ) / 9911) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((18144 : ℝ) / 9911))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((18144 : ℝ) / 9911)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((18144 : ℝ) / 9911)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((18144 : ℚ) / 9911) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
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
      have htD : (((241920 : ℚ) / 143429) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 59 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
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
            exact hf13
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 59 ({3, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 59 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((241920 : ℚ) / 143429) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 59 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({3, 59} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3, 59} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3, 59} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((241920 : ℚ) / 143429) - w20Fprod (insert 59 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({3, 59} : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((241920 : ℚ) / 143429) - w20Fprod (insert 59 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({3, 59} : Finset ℕ)))) ≤ (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((241920 : ℚ) / 143429) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0410
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((241920 : ℝ) / 143429) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((241920 : ℚ) / 143429) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((241920 : ℝ) / 143429))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((241920 : ℝ) / 143429)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((241920 : ℝ) / 143429)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((241920 : ℚ) / 143429) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((20160 : ℚ) / 11033) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 59 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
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
            exact hf13
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 59 ({3, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 59 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((20160 : ℚ) / 11033) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 59 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({59} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({59} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({59} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((20160 : ℚ) / 11033) - w20Fprod (insert 59 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({59} : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((20160 : ℚ) / 11033) - w20Fprod (insert 59 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({59} : Finset ℕ)))) ≤ (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((20160 : ℚ) / 11033) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0411
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((20160 : ℝ) / 11033) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((20160 : ℚ) / 11033) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((20160 : ℝ) / 11033))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((20160 : ℝ) / 11033)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((20160 : ℝ) / 11033)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((20160 : ℚ) / 11033) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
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
      have htD : (((249984 : ℚ) / 148291) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 61 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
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
            exact hf13
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 61 ({3, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 61 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((249984 : ℚ) / 148291) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 61 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({3, 61} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3, 61} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({3, 61} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((249984 : ℚ) / 148291) - w20Fprod (insert 61 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({3, 61} : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((249984 : ℚ) / 148291) - w20Fprod (insert 61 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({3, 61} : Finset ℕ)))) ≤ (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((249984 : ℚ) / 148291) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0412
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((249984 : ℝ) / 148291) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((249984 : ℚ) / 148291) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((249984 : ℝ) / 148291))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((249984 : ℝ) / 148291)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((249984 : ℝ) / 148291)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((249984 : ℚ) / 148291) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((20832 : ℚ) / 11407) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 61 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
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
            exact hf13
          · show (1 : ℕ) ≤ D.factorization 17
            rw [hexpD 17 (haqD 17 (by decide))]
            exact hf17)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 61 ({3, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 61 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((20832 : ℚ) / 11407) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 61 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({61} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({61} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 7 ({61} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((20832 : ℚ) / 11407) - w20Fprod (insert 61 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({61} : Finset ℕ)))) ≤
          ∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (((20832 : ℚ) / 11407) - w20Fprod (insert 61 ({3, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({61} : Finset ℕ)))) ≤ (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((20832 : ℚ) / 11407) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0413
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((20832 : ℝ) / 11407) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((20832 : ℚ) / 11407) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((20832 : ℝ) / 11407))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((20832 : ℝ) / 11407)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((20832 : ℝ) / 11407)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((20832 : ℚ) / 11407) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]

set_option maxHeartbeats 6400000 in
theorem w19gapA_qd_29 {M q D D' : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({7, 11, 13, 17} : Finset ℕ)) (hqmem : q ∈ w12QsA) :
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
  have hsuppD : D.primeFactors = insert q ({7, 11, 13, 17} : Finset ℕ) := by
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
  have hR0val : (3 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((3 : ℕ)).primeFactors = ({3} : Finset ℕ) := by rw [Nat.Prime.primeFactors (show Nat.Prime 3 by norm_num)]
  have hDivList : {1, 3} ⊆ ((3 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (3 : ℕ) ∣ M / D' := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hD'dvdM) (Nat.pos_of_ne_zero hD'0)).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hD'dvdM]
    show ((3 : ℕ)).factorization p ≤ M.factorization p - D'.factorization p
    by_cases hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((3 : ℕ)).factorization 3 = 1 := by rw [Nat.Prime.factorization (show Nat.Prime 3 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 3 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
        have h3 : 1 ≤ M.factorization 3 := (w20_betaA_min3 hβ)
        omega
      · have h1 : ((3 : ℕ)).factorization 7 = 0 := by rw [Nat.Prime.factorization (show Nat.Prime 3 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((3 : ℕ)).factorization 11 = 0 := by rw [Nat.Prime.factorization (show Nat.Prime 3 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((3 : ℕ)).factorization 13 = 0 := by rw [Nat.Prime.factorization (show Nat.Prime 3 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((3 : ℕ)).factorization 17 = 0 := by rw [Nat.Prime.factorization (show Nat.Prime 3 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp7 : p ≠ 7 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp13 : p ≠ 13 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((3 : ℕ)).factorization p = 0 := by rw [Nat.Prime.factorization (show Nat.Prime 3 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp7, hp11, hp13, hp17]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (3 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((3 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
    rw [hR0pf] at h1
    have h2 : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpD, hDne⟩
    rw [hsuppD] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl <;> rcases h2 with h | h | h | h | h <;> first | (subst h; simp at hqPV) | norm_num at h
  have hR0dvdMq : (3 : ℕ) ∣ (M * q) / D := by
    have hdiv : (M * q) / D = M / D' := by
      rw [hDeq, mul_comm M q, Nat.mul_div_mul_left _ _ hq.pos]
    rw [hdiv]
    exact hR0dvd
  have hf7 : 1 ≤ D'.factorization 7 := by
    have hmem : 7 ∈ D'.primeFactors := by rw [hS']; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd7 : 7 ∣ D' := by
    have h1 : (7 : ℕ) ^ 1 ∣ D' := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hD'0).mpr hf7
    simpa using h1
  have hdvdD7 : 7 ∣ D := dvd_trans hdvd7 hdvdD2D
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
  have hfamQD : (D : ℚ) * (∑ s ∈ ((3 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi (M * q) (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := (M * q)) (D := D) (R0 := (3 : ℕ)) (X := D) (mul_ne_zero hMne hq.ne_zero) hDne hDdvdMq hR0dvdMq (by norm_num) hdisj
    have h2 : (∑ s ∈ ((3 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((3 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((3 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((3 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((3 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((3 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) - (D : ℚ) * I D := by
      rw [← hsplit]
      ring
    linarith [h, h4, hσ]
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have htD : (((20736 : ℚ) / 12155) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 5 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 5
          exact le_of_eq hbq.symm
        · show (1 : ℕ) ≤ D.factorization 7
          rw [hexpD 7 (haqD 7 (by decide))]
          exact hf7
        · show (1 : ℕ) ≤ D.factorization 11
          rw [hexpD 11 (haqD 11 (by decide))]
          exact hf11
        · show (1 : ℕ) ≤ D.factorization 13
          rw [hexpD 13 (haqD 13 (by decide))]
          exact hf13
        · show (1 : ℕ) ≤ D.factorization 17
          rw [hexpD 17 (haqD 17 (by decide))]
          exact hf17)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 5 ({7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 5 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((20736 : ℚ) / 12155) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hBle1 : ∀ s ∈ ({3} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 5 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) := by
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
        · show e.factorization 7 ≤ w20Kappa 3 ({5} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 3 ({5} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 3 ({5} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 ({5} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (((20736 : ℚ) / 12155) - w20Fprod (insert 5 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)))) ≤
        ∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, htD]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (((20736 : ℚ) / 12155) - w20Fprod (insert 5 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)))) ≤ (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfamQD]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((20736 : ℚ) / 12155) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Aqd_0414
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      linarith [hmul, hD1]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((20736 : ℝ) / 12155) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((20736 : ℚ) / 12155) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((20736 : ℝ) / 12155))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((20736 : ℝ) / 12155)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((20736 : ℝ) / 12155)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((20736 : ℚ) / 12155) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have htD : (((69120 : ℚ) / 46189) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 19 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 19
          exact le_of_eq hbq.symm
        · show (1 : ℕ) ≤ D.factorization 7
          rw [hexpD 7 (haqD 7 (by decide))]
          exact hf7
        · show (1 : ℕ) ≤ D.factorization 11
          rw [hexpD 11 (haqD 11 (by decide))]
          exact hf11
        · show (1 : ℕ) ≤ D.factorization 13
          rw [hexpD 13 (haqD 13 (by decide))]
          exact hf13
        · show (1 : ℕ) ≤ D.factorization 17
          rw [hexpD 17 (haqD 17 (by decide))]
          exact hf17)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 19 ({7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 19 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((69120 : ℚ) / 46189) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hBle1 : ∀ s ∈ ({3} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 19 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({19} : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := ({19} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 3 ({19} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 19 ≤ D.factorization 19 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 19
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 7 ≤ w20Kappa 3 ({19} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 3 ({19} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 3 ({19} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 ({19} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (((69120 : ℚ) / 46189) - w20Fprod (insert 19 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({19} : Finset ℕ)))) ≤
        ∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, htD]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (((69120 : ℚ) / 46189) - w20Fprod (insert 19 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({19} : Finset ℕ)))) ≤ (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfamQD]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((69120 : ℚ) / 46189) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Aqd_0415
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      linarith [hmul, hD1]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((69120 : ℝ) / 46189) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((69120 : ℚ) / 46189) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((69120 : ℝ) / 46189))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((69120 : ℝ) / 46189)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((69120 : ℝ) / 46189)) + 1 / 1000) ≤
        (Psi (M * 19) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((69120 : ℚ) / 46189) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have htD : (((82944 : ℚ) / 55913) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 23 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 23
          exact le_of_eq hbq.symm
        · show (1 : ℕ) ≤ D.factorization 7
          rw [hexpD 7 (haqD 7 (by decide))]
          exact hf7
        · show (1 : ℕ) ≤ D.factorization 11
          rw [hexpD 11 (haqD 11 (by decide))]
          exact hf11
        · show (1 : ℕ) ≤ D.factorization 13
          rw [hexpD 13 (haqD 13 (by decide))]
          exact hf13
        · show (1 : ℕ) ≤ D.factorization 17
          rw [hexpD 17 (haqD 17 (by decide))]
          exact hf17)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 23 ({7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 23 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((82944 : ℚ) / 55913) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hBle1 : ∀ s ∈ ({3} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 23 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({23} : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := ({23} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 23 ≤ w20Kappa 3 ({23} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 23 ≤ D.factorization 23 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 23
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 7 ≤ w20Kappa 3 ({23} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 3 ({23} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 3 ({23} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 ({23} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (((82944 : ℚ) / 55913) - w20Fprod (insert 23 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({23} : Finset ℕ)))) ≤
        ∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, htD]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (((82944 : ℚ) / 55913) - w20Fprod (insert 23 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({23} : Finset ℕ)))) ≤ (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfamQD]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((82944 : ℚ) / 55913) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Aqd_0416
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      linarith [hmul, hD1]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((82944 : ℝ) / 55913) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((82944 : ℚ) / 55913) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((82944 : ℝ) / 55913))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((82944 : ℝ) / 55913)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((82944 : ℝ) / 55913)) + 1 / 1000) ≤
        (Psi (M * 23) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((82944 : ℚ) / 55913) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have htD : (((103680 : ℚ) / 70499) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 29 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 29
          exact le_of_eq hbq.symm
        · show (1 : ℕ) ≤ D.factorization 7
          rw [hexpD 7 (haqD 7 (by decide))]
          exact hf7
        · show (1 : ℕ) ≤ D.factorization 11
          rw [hexpD 11 (haqD 11 (by decide))]
          exact hf11
        · show (1 : ℕ) ≤ D.factorization 13
          rw [hexpD 13 (haqD 13 (by decide))]
          exact hf13
        · show (1 : ℕ) ≤ D.factorization 17
          rw [hexpD 17 (haqD 17 (by decide))]
          exact hf17)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 29 ({7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 29 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((103680 : ℚ) / 70499) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hBle1 : ∀ s ∈ ({3} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 29 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) := by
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
        · show e.factorization 7 ≤ w20Kappa 3 ({29} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 3 ({29} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 3 ({29} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 ({29} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (((103680 : ℚ) / 70499) - w20Fprod (insert 29 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)))) ≤
        ∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, htD]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (((103680 : ℚ) / 70499) - w20Fprod (insert 29 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)))) ≤ (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfamQD]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((103680 : ℚ) / 70499) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Aqd_0417
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      linarith [hmul, hD1]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((103680 : ℝ) / 70499) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((103680 : ℚ) / 70499) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((103680 : ℝ) / 70499))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((103680 : ℝ) / 70499)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((103680 : ℝ) / 70499)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((103680 : ℚ) / 70499) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have htD : (((110592 : ℚ) / 75361) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 31 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 31
          exact le_of_eq hbq.symm
        · show (1 : ℕ) ≤ D.factorization 7
          rw [hexpD 7 (haqD 7 (by decide))]
          exact hf7
        · show (1 : ℕ) ≤ D.factorization 11
          rw [hexpD 11 (haqD 11 (by decide))]
          exact hf11
        · show (1 : ℕ) ≤ D.factorization 13
          rw [hexpD 13 (haqD 13 (by decide))]
          exact hf13
        · show (1 : ℕ) ≤ D.factorization 17
          rw [hexpD 17 (haqD 17 (by decide))]
          exact hf17)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 31 ({7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 31 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((110592 : ℚ) / 75361) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hBle1 : ∀ s ∈ ({3} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 31 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({31} : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := ({31} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 31 ≤ w20Kappa 3 ({31} : Finset ℕ) 31
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 31 ≤ D.factorization 31 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 31
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 7 ≤ w20Kappa 3 ({31} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 3 ({31} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 3 ({31} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 ({31} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (((110592 : ℚ) / 75361) - w20Fprod (insert 31 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({31} : Finset ℕ)))) ≤
        ∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, htD]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (((110592 : ℚ) / 75361) - w20Fprod (insert 31 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({31} : Finset ℕ)))) ≤ (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfamQD]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((110592 : ℚ) / 75361) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Aqd_0418
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      linarith [hmul, hD1]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((110592 : ℝ) / 75361) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((110592 : ℚ) / 75361) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((110592 : ℝ) / 75361))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((110592 : ℝ) / 75361)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((110592 : ℝ) / 75361)) + 1 / 1000) ≤
        (Psi (M * 31) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((110592 : ℚ) / 75361) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have htD : (((131328 : ℚ) / 89947) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 37 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 37
          exact le_of_eq hbq.symm
        · show (1 : ℕ) ≤ D.factorization 7
          rw [hexpD 7 (haqD 7 (by decide))]
          exact hf7
        · show (1 : ℕ) ≤ D.factorization 11
          rw [hexpD 11 (haqD 11 (by decide))]
          exact hf11
        · show (1 : ℕ) ≤ D.factorization 13
          rw [hexpD 13 (haqD 13 (by decide))]
          exact hf13
        · show (1 : ℕ) ≤ D.factorization 17
          rw [hexpD 17 (haqD 17 (by decide))]
          exact hf17)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 37 ({7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 37 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((131328 : ℚ) / 89947) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hBle1 : ∀ s ∈ ({3} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 37 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({37} : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := ({37} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 37 ≤ w20Kappa 3 ({37} : Finset ℕ) 37
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 37 ≤ D.factorization 37 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 37
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 7 ≤ w20Kappa 3 ({37} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 3 ({37} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 3 ({37} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 ({37} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (((131328 : ℚ) / 89947) - w20Fprod (insert 37 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({37} : Finset ℕ)))) ≤
        ∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, htD]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (((131328 : ℚ) / 89947) - w20Fprod (insert 37 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({37} : Finset ℕ)))) ≤ (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfamQD]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((131328 : ℚ) / 89947) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Aqd_0419
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      linarith [hmul, hD1]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((131328 : ℝ) / 89947) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((131328 : ℚ) / 89947) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((131328 : ℝ) / 89947))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((131328 : ℝ) / 89947)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((131328 : ℝ) / 89947)) + 1 / 1000) ≤
        (Psi (M * 37) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((131328 : ℚ) / 89947) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have htD : (((145152 : ℚ) / 99671) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 41 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 41
          exact le_of_eq hbq.symm
        · show (1 : ℕ) ≤ D.factorization 7
          rw [hexpD 7 (haqD 7 (by decide))]
          exact hf7
        · show (1 : ℕ) ≤ D.factorization 11
          rw [hexpD 11 (haqD 11 (by decide))]
          exact hf11
        · show (1 : ℕ) ≤ D.factorization 13
          rw [hexpD 13 (haqD 13 (by decide))]
          exact hf13
        · show (1 : ℕ) ≤ D.factorization 17
          rw [hexpD 17 (haqD 17 (by decide))]
          exact hf17)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 41 ({7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 41 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((145152 : ℚ) / 99671) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hBle1 : ∀ s ∈ ({3} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 41 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({41} : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := ({41} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 41 ≤ w20Kappa 3 ({41} : Finset ℕ) 41
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 41 ≤ D.factorization 41 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 41
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 7 ≤ w20Kappa 3 ({41} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 3 ({41} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 3 ({41} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 ({41} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (((145152 : ℚ) / 99671) - w20Fprod (insert 41 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({41} : Finset ℕ)))) ≤
        ∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, htD]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (((145152 : ℚ) / 99671) - w20Fprod (insert 41 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({41} : Finset ℕ)))) ≤ (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfamQD]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((145152 : ℚ) / 99671) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Aqd_0420
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      linarith [hmul, hD1]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((145152 : ℝ) / 99671) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((145152 : ℚ) / 99671) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((145152 : ℝ) / 99671))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((145152 : ℝ) / 99671)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((145152 : ℝ) / 99671)) + 1 / 1000) ≤
        (Psi (M * 41) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((145152 : ℚ) / 99671) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have htD : (((13824 : ℚ) / 9503) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 43 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 43
          exact le_of_eq hbq.symm
        · show (1 : ℕ) ≤ D.factorization 7
          rw [hexpD 7 (haqD 7 (by decide))]
          exact hf7
        · show (1 : ℕ) ≤ D.factorization 11
          rw [hexpD 11 (haqD 11 (by decide))]
          exact hf11
        · show (1 : ℕ) ≤ D.factorization 13
          rw [hexpD 13 (haqD 13 (by decide))]
          exact hf13
        · show (1 : ℕ) ≤ D.factorization 17
          rw [hexpD 17 (haqD 17 (by decide))]
          exact hf17)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 43 ({7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 43 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((13824 : ℚ) / 9503) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hBle1 : ∀ s ∈ ({3} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 43 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({43} : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := ({43} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 43 ≤ w20Kappa 3 ({43} : Finset ℕ) 43
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 43 ≤ D.factorization 43 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 43
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 7 ≤ w20Kappa 3 ({43} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 3 ({43} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 3 ({43} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 ({43} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (((13824 : ℚ) / 9503) - w20Fprod (insert 43 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({43} : Finset ℕ)))) ≤
        ∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, htD]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (((13824 : ℚ) / 9503) - w20Fprod (insert 43 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({43} : Finset ℕ)))) ≤ (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfamQD]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((13824 : ℚ) / 9503) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Aqd_0421
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      linarith [hmul, hD1]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((13824 : ℝ) / 9503) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((13824 : ℚ) / 9503) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((13824 : ℝ) / 9503))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((13824 : ℝ) / 9503)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((13824 : ℝ) / 9503)) + 1 / 1000) ≤
        (Psi (M * 43) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((13824 : ℚ) / 9503) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have htD : (((165888 : ℚ) / 114257) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 47 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 47
          exact le_of_eq hbq.symm
        · show (1 : ℕ) ≤ D.factorization 7
          rw [hexpD 7 (haqD 7 (by decide))]
          exact hf7
        · show (1 : ℕ) ≤ D.factorization 11
          rw [hexpD 11 (haqD 11 (by decide))]
          exact hf11
        · show (1 : ℕ) ≤ D.factorization 13
          rw [hexpD 13 (haqD 13 (by decide))]
          exact hf13
        · show (1 : ℕ) ≤ D.factorization 17
          rw [hexpD 17 (haqD 17 (by decide))]
          exact hf17)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 47 ({7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 47 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((165888 : ℚ) / 114257) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hBle1 : ∀ s ∈ ({3} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 47 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({47} : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := ({47} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 47 ≤ w20Kappa 3 ({47} : Finset ℕ) 47
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 47 ≤ D.factorization 47 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 47
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 7 ≤ w20Kappa 3 ({47} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 3 ({47} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 3 ({47} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 ({47} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (((165888 : ℚ) / 114257) - w20Fprod (insert 47 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({47} : Finset ℕ)))) ≤
        ∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, htD]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (((165888 : ℚ) / 114257) - w20Fprod (insert 47 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({47} : Finset ℕ)))) ≤ (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfamQD]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((165888 : ℚ) / 114257) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Aqd_0422
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      linarith [hmul, hD1]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((165888 : ℝ) / 114257) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((165888 : ℚ) / 114257) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((165888 : ℝ) / 114257))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((165888 : ℝ) / 114257)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((165888 : ℝ) / 114257)) + 1 / 1000) ≤
        (Psi (M * 47) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((165888 : ℚ) / 114257) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have htD : (((186624 : ℚ) / 128843) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 53 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 53
          exact le_of_eq hbq.symm
        · show (1 : ℕ) ≤ D.factorization 7
          rw [hexpD 7 (haqD 7 (by decide))]
          exact hf7
        · show (1 : ℕ) ≤ D.factorization 11
          rw [hexpD 11 (haqD 11 (by decide))]
          exact hf11
        · show (1 : ℕ) ≤ D.factorization 13
          rw [hexpD 13 (haqD 13 (by decide))]
          exact hf13
        · show (1 : ℕ) ≤ D.factorization 17
          rw [hexpD 17 (haqD 17 (by decide))]
          exact hf17)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 53 ({7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 53 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((186624 : ℚ) / 128843) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hBle1 : ∀ s ∈ ({3} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 53 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({53} : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := ({53} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 53 ≤ w20Kappa 3 ({53} : Finset ℕ) 53
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 53 ≤ D.factorization 53 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 53
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 7 ≤ w20Kappa 3 ({53} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 3 ({53} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 3 ({53} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 ({53} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (((186624 : ℚ) / 128843) - w20Fprod (insert 53 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({53} : Finset ℕ)))) ≤
        ∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, htD]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (((186624 : ℚ) / 128843) - w20Fprod (insert 53 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({53} : Finset ℕ)))) ≤ (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfamQD]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((186624 : ℚ) / 128843) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Aqd_0423
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      linarith [hmul, hD1]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((186624 : ℝ) / 128843) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((186624 : ℚ) / 128843) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((186624 : ℝ) / 128843))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((186624 : ℝ) / 128843)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((186624 : ℝ) / 128843)) + 1 / 1000) ≤
        (Psi (M * 53) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((186624 : ℚ) / 128843) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have htD : (((207360 : ℚ) / 143429) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 59 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 59
          exact le_of_eq hbq.symm
        · show (1 : ℕ) ≤ D.factorization 7
          rw [hexpD 7 (haqD 7 (by decide))]
          exact hf7
        · show (1 : ℕ) ≤ D.factorization 11
          rw [hexpD 11 (haqD 11 (by decide))]
          exact hf11
        · show (1 : ℕ) ≤ D.factorization 13
          rw [hexpD 13 (haqD 13 (by decide))]
          exact hf13
        · show (1 : ℕ) ≤ D.factorization 17
          rw [hexpD 17 (haqD 17 (by decide))]
          exact hf17)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 59 ({7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 59 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((207360 : ℚ) / 143429) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hBle1 : ∀ s ∈ ({3} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 59 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({59} : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := ({59} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 59 ≤ w20Kappa 3 ({59} : Finset ℕ) 59
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 59 ≤ D.factorization 59 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 59
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 7 ≤ w20Kappa 3 ({59} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 3 ({59} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 3 ({59} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 ({59} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (((207360 : ℚ) / 143429) - w20Fprod (insert 59 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({59} : Finset ℕ)))) ≤
        ∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, htD]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (((207360 : ℚ) / 143429) - w20Fprod (insert 59 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({59} : Finset ℕ)))) ≤ (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfamQD]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((207360 : ℚ) / 143429) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Aqd_0424
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      linarith [hmul, hD1]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((207360 : ℝ) / 143429) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((207360 : ℚ) / 143429) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((207360 : ℝ) / 143429))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((207360 : ℝ) / 143429)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((207360 : ℝ) / 143429)) + 1 / 1000) ≤
        (Psi (M * 59) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((207360 : ℚ) / 143429) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have htD : (((214272 : ℚ) / 148291) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 61 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 61
          exact le_of_eq hbq.symm
        · show (1 : ℕ) ≤ D.factorization 7
          rw [hexpD 7 (haqD 7 (by decide))]
          exact hf7
        · show (1 : ℕ) ≤ D.factorization 11
          rw [hexpD 11 (haqD 11 (by decide))]
          exact hf11
        · show (1 : ℕ) ≤ D.factorization 13
          rw [hexpD 13 (haqD 13 (by decide))]
          exact hf13
        · show (1 : ℕ) ≤ D.factorization 17
          rw [hexpD 17 (haqD 17 (by decide))]
          exact hf17)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 61 ({7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 61 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1)))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((214272 : ℚ) / 148291) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hBle1 : ∀ s ∈ ({3} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 61 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({61} : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := ({61} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 61 ≤ w20Kappa 3 ({61} : Finset ℕ) 61
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 61 ≤ D.factorization 61 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 61
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 7 ≤ w20Kappa 3 ({61} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 3 ({61} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 3 ({61} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 ({61} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (((214272 : ℚ) / 148291) - w20Fprod (insert 61 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({61} : Finset ℕ)))) ≤
        ∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, htD]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (((214272 : ℚ) / 148291) - w20Fprod (insert 61 ({7, 11, 13, 17} : Finset ℕ)) (w20Kappa s ({61} : Finset ℕ)))) ≤ (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfamQD]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((214272 : ℚ) / 148291) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Aqd_0425
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      linarith [hmul, hD1]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((214272 : ℝ) / 148291) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((214272 : ℚ) / 148291) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((214272 : ℝ) / 148291))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((214272 : ℝ) / 148291)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((214272 : ℝ) / 148291)) + 1 / 1000) ≤
        (Psi (M * 61) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((214272 : ℚ) / 148291) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]

end Erdos470
