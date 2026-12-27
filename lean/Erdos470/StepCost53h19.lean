import Erdos470.StepCost53h0
import Erdos470.StepCost53h3
import Mathlib.Tactic

namespace Erdos470



open Finset

set_option maxHeartbeats 6400000 in
theorem w20gapA_qd_PV_b2_q19 {M q D D' : ℕ} (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDmem : D ∈ (M * q).properDivisors) (hgt : 100000000 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({3, 7, 11, 13, 17} : Finset ℕ)) (hqmem : q ∈ w12QsA)
    (hb3 : ¬ D.factorization 3 ≤ 1) (hqeq : q = 19) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + Real.sqrt (41 * (D : ℝ) / 30) ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  obtain ⟨hq, hqnM, hqodd, hM0, hModd, hdef, hIlow, hIhi⟩ := hadm
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDdvdMq : D ∣ M * q := (Nat.mem_properDivisors.mp hDmem).1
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
  have hsuppD : D.primeFactors = insert q ({3, 7, 11, 13, 17} : Finset ℕ) := by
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
  have hfD3 : 1 ≤ D.factorization 3 := by
    rw [hexpD 3 (haqD 3 (by decide))]
    exact hf3
  have hfD7 : 1 ≤ D.factorization 7 := by
    rw [hexpD 7 (haqD 7 (by decide))]
    exact hf7
  have hfD11 : 1 ≤ D.factorization 11 := by
    rw [hexpD 11 (haqD 11 (by decide))]
    exact hf11
  have hfD13 : 1 ≤ D.factorization 13 := by
    rw [hexpD 13 (haqD 13 (by decide))]
    exact hf13
  have hfD17 : 1 ≤ D.factorization 17 := by
    rw [hexpD 17 (haqD 17 (by decide))]
    exact hf17
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  by_cases hMeq : M = D'
  · exfalso
    have hID : I D = I D' * (1 + 1 / (q : ℚ)) := by
      rw [w20_I_eq_prod hDne, w20_I_eq_prod hD'0, hsuppD, hS', Finset.prod_insert hqPV]
      have hprod : (∏ p ∈ ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (D.factorization p + 1), (1 / (p : ℚ)) ^ k) =
          ∏ p ∈ ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (D'.factorization p + 1), (1 / (p : ℚ)) ^ k := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [hexpD p (haqD p hp)]
      rw [hprod, hbq]
      have hsum2 : (∑ k ∈ Finset.range (1 + 1), (1 / (q : ℚ)) ^ k) = 1 + 1 / (q : ℚ) := by
        norm_num [Finset.sum_range_succ]
      rw [hsum2]
      ring
    have hIlow' : (2 * (q : ℚ)) / ((q : ℚ) + 1) < I D' := by
      rw [← hMeq]
      exact hIlow
    have h2 : I D' * (1 + 1 / (q : ℚ)) < 2 := by
      rw [← hID]
      exact hIlt2
    have h3 : I D' < (2 * (q : ℚ)) / ((q : ℚ) + 1) := by
      have hqposQ : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq.pos
      rw [lt_div_iff₀ (by positivity : (0 : ℚ) < (q : ℚ) + 1)]
      have heq : I D' * ((q : ℚ) + 1) = (q : ℚ) * (I D' * (1 + 1 / (q : ℚ))) := by
        field_simp
      rw [heq]
      have hlt := mul_lt_mul_of_pos_left h2 hqposQ
      linarith [hlt]
    linarith [hIlow', h3]
  obtain ⟨p, hpMne⟩ : ∃ p, M.factorization p ≠ D'.factorization p := by
    by_contra hc
    push_neg at hc
    exact hMeq (Nat.eq_of_factorization_eq hMne hD'0 hc)
  have hple : D'.factorization p ≤ M.factorization p :=
    (Nat.factorization_le_iff_dvd hD'0 hMne).mpr hD'dvdM p
  have hpgt : D'.factorization p < M.factorization p :=
    lt_of_le_of_ne hple (fun h => hpMne h.symm)
  have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := by
    have hmem : p ∈ M.primeFactors := by
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr (ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hpgt))
    rwa [w20_betaA_supp hβ hpmax hModd hM0] at hmem
  subst hqeq
  have hfL3 : 2 ≤ D'.factorization 3 := by
    have h2 := hexpD 3 (haqD 3 (by decide))
    omega
  · have htD : (((7680 : ℚ) / 3553) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 19 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 19
          exact le_of_eq hbq.symm
        · show (2 : ℕ) ≤ D.factorization 3
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hfL3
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
      have heval : (∏ p ∈ insert 19 ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 19 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((7680 : ℚ) / 3553) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
    rcases hpPV with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have h2 : (2 : ℚ) ≤ (((7680 : ℚ) / 3553) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((7680 : ℚ) / 3553) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((7680 : ℚ) / 3553) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((7680 : ℚ) / 3553) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((7680 : ℚ) / 3553) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]




open Finset

set_option maxHeartbeats 6400000 in
theorem w20gapA_qd_PV_b2_q23 {M q D D' : ℕ} (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDmem : D ∈ (M * q).properDivisors) (hgt : 100000000 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({3, 7, 11, 13, 17} : Finset ℕ)) (hqmem : q ∈ w12QsA)
    (hb3 : ¬ D.factorization 3 ≤ 1) (hqeq : q = 23) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + Real.sqrt (41 * (D : ℝ) / 30) ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  obtain ⟨hq, hqnM, hqodd, hM0, hModd, hdef, hIlow, hIhi⟩ := hadm
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDdvdMq : D ∣ M * q := (Nat.mem_properDivisors.mp hDmem).1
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
  have hsuppD : D.primeFactors = insert q ({3, 7, 11, 13, 17} : Finset ℕ) := by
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
  have hfD3 : 1 ≤ D.factorization 3 := by
    rw [hexpD 3 (haqD 3 (by decide))]
    exact hf3
  have hfD7 : 1 ≤ D.factorization 7 := by
    rw [hexpD 7 (haqD 7 (by decide))]
    exact hf7
  have hfD11 : 1 ≤ D.factorization 11 := by
    rw [hexpD 11 (haqD 11 (by decide))]
    exact hf11
  have hfD13 : 1 ≤ D.factorization 13 := by
    rw [hexpD 13 (haqD 13 (by decide))]
    exact hf13
  have hfD17 : 1 ≤ D.factorization 17 := by
    rw [hexpD 17 (haqD 17 (by decide))]
    exact hf17
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  by_cases hMeq : M = D'
  · exfalso
    have hID : I D = I D' * (1 + 1 / (q : ℚ)) := by
      rw [w20_I_eq_prod hDne, w20_I_eq_prod hD'0, hsuppD, hS', Finset.prod_insert hqPV]
      have hprod : (∏ p ∈ ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (D.factorization p + 1), (1 / (p : ℚ)) ^ k) =
          ∏ p ∈ ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (D'.factorization p + 1), (1 / (p : ℚ)) ^ k := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [hexpD p (haqD p hp)]
      rw [hprod, hbq]
      have hsum2 : (∑ k ∈ Finset.range (1 + 1), (1 / (q : ℚ)) ^ k) = 1 + 1 / (q : ℚ) := by
        norm_num [Finset.sum_range_succ]
      rw [hsum2]
      ring
    have hIlow' : (2 * (q : ℚ)) / ((q : ℚ) + 1) < I D' := by
      rw [← hMeq]
      exact hIlow
    have h2 : I D' * (1 + 1 / (q : ℚ)) < 2 := by
      rw [← hID]
      exact hIlt2
    have h3 : I D' < (2 * (q : ℚ)) / ((q : ℚ) + 1) := by
      have hqposQ : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq.pos
      rw [lt_div_iff₀ (by positivity : (0 : ℚ) < (q : ℚ) + 1)]
      have heq : I D' * ((q : ℚ) + 1) = (q : ℚ) * (I D' * (1 + 1 / (q : ℚ))) := by
        field_simp
      rw [heq]
      have hlt := mul_lt_mul_of_pos_left h2 hqposQ
      linarith [hlt]
    linarith [hIlow', h3]
  obtain ⟨p, hpMne⟩ : ∃ p, M.factorization p ≠ D'.factorization p := by
    by_contra hc
    push_neg at hc
    exact hMeq (Nat.eq_of_factorization_eq hMne hD'0 hc)
  have hple : D'.factorization p ≤ M.factorization p :=
    (Nat.factorization_le_iff_dvd hD'0 hMne).mpr hD'dvdM p
  have hpgt : D'.factorization p < M.factorization p :=
    lt_of_le_of_ne hple (fun h => hpMne h.symm)
  have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := by
    have hmem : p ∈ M.primeFactors := by
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr (ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hpgt))
    rwa [w20_betaA_supp hβ hpmax hModd hM0] at hmem
  subst hqeq
  have hfL3 : 2 ≤ D'.factorization 3 := by
    have h2 := hexpD 3 (haqD 3 (by decide))
    omega
  · have htD : (((9216 : ℚ) / 4301) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 23 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 23
          exact le_of_eq hbq.symm
        · show (2 : ℕ) ≤ D.factorization 3
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hfL3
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
      have heval : (∏ p ∈ insert 23 ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 23 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((9216 : ℚ) / 4301) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
    rcases hpPV with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have h2 : (2 : ℚ) ≤ (((9216 : ℚ) / 4301) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((9216 : ℚ) / 4301) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((9216 : ℚ) / 4301) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((9216 : ℚ) / 4301) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((9216 : ℚ) / 4301) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]




open Finset

set_option maxHeartbeats 6400000 in
theorem w20gapA_qd_PV_b2_q29 {M q D D' : ℕ} (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDmem : D ∈ (M * q).properDivisors) (hgt : 100000000 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({3, 7, 11, 13, 17} : Finset ℕ)) (hqmem : q ∈ w12QsA)
    (hb3 : ¬ D.factorization 3 ≤ 1) (hqeq : q = 29) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + Real.sqrt (41 * (D : ℝ) / 30) ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  obtain ⟨hq, hqnM, hqodd, hM0, hModd, hdef, hIlow, hIhi⟩ := hadm
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDdvdMq : D ∣ M * q := (Nat.mem_properDivisors.mp hDmem).1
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
  have hsuppD : D.primeFactors = insert q ({3, 7, 11, 13, 17} : Finset ℕ) := by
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
  have hfD3 : 1 ≤ D.factorization 3 := by
    rw [hexpD 3 (haqD 3 (by decide))]
    exact hf3
  have hfD7 : 1 ≤ D.factorization 7 := by
    rw [hexpD 7 (haqD 7 (by decide))]
    exact hf7
  have hfD11 : 1 ≤ D.factorization 11 := by
    rw [hexpD 11 (haqD 11 (by decide))]
    exact hf11
  have hfD13 : 1 ≤ D.factorization 13 := by
    rw [hexpD 13 (haqD 13 (by decide))]
    exact hf13
  have hfD17 : 1 ≤ D.factorization 17 := by
    rw [hexpD 17 (haqD 17 (by decide))]
    exact hf17
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  by_cases hMeq : M = D'
  · exfalso
    have hID : I D = I D' * (1 + 1 / (q : ℚ)) := by
      rw [w20_I_eq_prod hDne, w20_I_eq_prod hD'0, hsuppD, hS', Finset.prod_insert hqPV]
      have hprod : (∏ p ∈ ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (D.factorization p + 1), (1 / (p : ℚ)) ^ k) =
          ∏ p ∈ ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (D'.factorization p + 1), (1 / (p : ℚ)) ^ k := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [hexpD p (haqD p hp)]
      rw [hprod, hbq]
      have hsum2 : (∑ k ∈ Finset.range (1 + 1), (1 / (q : ℚ)) ^ k) = 1 + 1 / (q : ℚ) := by
        norm_num [Finset.sum_range_succ]
      rw [hsum2]
      ring
    have hIlow' : (2 * (q : ℚ)) / ((q : ℚ) + 1) < I D' := by
      rw [← hMeq]
      exact hIlow
    have h2 : I D' * (1 + 1 / (q : ℚ)) < 2 := by
      rw [← hID]
      exact hIlt2
    have h3 : I D' < (2 * (q : ℚ)) / ((q : ℚ) + 1) := by
      have hqposQ : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq.pos
      rw [lt_div_iff₀ (by positivity : (0 : ℚ) < (q : ℚ) + 1)]
      have heq : I D' * ((q : ℚ) + 1) = (q : ℚ) * (I D' * (1 + 1 / (q : ℚ))) := by
        field_simp
      rw [heq]
      have hlt := mul_lt_mul_of_pos_left h2 hqposQ
      linarith [hlt]
    linarith [hIlow', h3]
  obtain ⟨p, hpMne⟩ : ∃ p, M.factorization p ≠ D'.factorization p := by
    by_contra hc
    push_neg at hc
    exact hMeq (Nat.eq_of_factorization_eq hMne hD'0 hc)
  have hple : D'.factorization p ≤ M.factorization p :=
    (Nat.factorization_le_iff_dvd hD'0 hMne).mpr hD'dvdM p
  have hpgt : D'.factorization p < M.factorization p :=
    lt_of_le_of_ne hple (fun h => hpMne h.symm)
  have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := by
    have hmem : p ∈ M.primeFactors := by
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr (ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hpgt))
    rwa [w20_betaA_supp hβ hpmax hModd hM0] at hmem
  subst hqeq
  have hfL3 : 2 ≤ D'.factorization 3 := by
    have h2 := hexpD 3 (haqD 3 (by decide))
    omega
  · have htD : (((11520 : ℚ) / 5423) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 29 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 29
          exact le_of_eq hbq.symm
        · show (2 : ℕ) ≤ D.factorization 3
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hfL3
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
      have heval : (∏ p ∈ insert 29 ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 29 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((11520 : ℚ) / 5423) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
    rcases hpPV with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have h2 : (2 : ℚ) ≤ (((11520 : ℚ) / 5423) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((11520 : ℚ) / 5423) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((11520 : ℚ) / 5423) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((11520 : ℚ) / 5423) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((11520 : ℚ) / 5423) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]




open Finset

set_option maxHeartbeats 6400000 in
theorem w20gapA_qd_PV_b2_q31 {M q D D' : ℕ} (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDmem : D ∈ (M * q).properDivisors) (hgt : 100000000 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({3, 7, 11, 13, 17} : Finset ℕ)) (hqmem : q ∈ w12QsA)
    (hb3 : ¬ D.factorization 3 ≤ 1) (hqeq : q = 31) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + Real.sqrt (41 * (D : ℝ) / 30) ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  obtain ⟨hq, hqnM, hqodd, hM0, hModd, hdef, hIlow, hIhi⟩ := hadm
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDdvdMq : D ∣ M * q := (Nat.mem_properDivisors.mp hDmem).1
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
  have hsuppD : D.primeFactors = insert q ({3, 7, 11, 13, 17} : Finset ℕ) := by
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
  have hfD3 : 1 ≤ D.factorization 3 := by
    rw [hexpD 3 (haqD 3 (by decide))]
    exact hf3
  have hfD7 : 1 ≤ D.factorization 7 := by
    rw [hexpD 7 (haqD 7 (by decide))]
    exact hf7
  have hfD11 : 1 ≤ D.factorization 11 := by
    rw [hexpD 11 (haqD 11 (by decide))]
    exact hf11
  have hfD13 : 1 ≤ D.factorization 13 := by
    rw [hexpD 13 (haqD 13 (by decide))]
    exact hf13
  have hfD17 : 1 ≤ D.factorization 17 := by
    rw [hexpD 17 (haqD 17 (by decide))]
    exact hf17
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  by_cases hMeq : M = D'
  · exfalso
    have hID : I D = I D' * (1 + 1 / (q : ℚ)) := by
      rw [w20_I_eq_prod hDne, w20_I_eq_prod hD'0, hsuppD, hS', Finset.prod_insert hqPV]
      have hprod : (∏ p ∈ ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (D.factorization p + 1), (1 / (p : ℚ)) ^ k) =
          ∏ p ∈ ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (D'.factorization p + 1), (1 / (p : ℚ)) ^ k := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [hexpD p (haqD p hp)]
      rw [hprod, hbq]
      have hsum2 : (∑ k ∈ Finset.range (1 + 1), (1 / (q : ℚ)) ^ k) = 1 + 1 / (q : ℚ) := by
        norm_num [Finset.sum_range_succ]
      rw [hsum2]
      ring
    have hIlow' : (2 * (q : ℚ)) / ((q : ℚ) + 1) < I D' := by
      rw [← hMeq]
      exact hIlow
    have h2 : I D' * (1 + 1 / (q : ℚ)) < 2 := by
      rw [← hID]
      exact hIlt2
    have h3 : I D' < (2 * (q : ℚ)) / ((q : ℚ) + 1) := by
      have hqposQ : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq.pos
      rw [lt_div_iff₀ (by positivity : (0 : ℚ) < (q : ℚ) + 1)]
      have heq : I D' * ((q : ℚ) + 1) = (q : ℚ) * (I D' * (1 + 1 / (q : ℚ))) := by
        field_simp
      rw [heq]
      have hlt := mul_lt_mul_of_pos_left h2 hqposQ
      linarith [hlt]
    linarith [hIlow', h3]
  obtain ⟨p, hpMne⟩ : ∃ p, M.factorization p ≠ D'.factorization p := by
    by_contra hc
    push_neg at hc
    exact hMeq (Nat.eq_of_factorization_eq hMne hD'0 hc)
  have hple : D'.factorization p ≤ M.factorization p :=
    (Nat.factorization_le_iff_dvd hD'0 hMne).mpr hD'dvdM p
  have hpgt : D'.factorization p < M.factorization p :=
    lt_of_le_of_ne hple (fun h => hpMne h.symm)
  have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := by
    have hmem : p ∈ M.primeFactors := by
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr (ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hpgt))
    rwa [w20_betaA_supp hβ hpmax hModd hM0] at hmem
  subst hqeq
  have hfL3 : 2 ≤ D'.factorization 3 := by
    have h2 := hexpD 3 (haqD 3 (by decide))
    omega
  · have htD : (((12288 : ℚ) / 5797) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 31 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 31
          exact le_of_eq hbq.symm
        · show (2 : ℕ) ≤ D.factorization 3
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hfL3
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
      have heval : (∏ p ∈ insert 31 ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 31 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((12288 : ℚ) / 5797) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
    rcases hpPV with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have h2 : (2 : ℚ) ≤ (((12288 : ℚ) / 5797) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((12288 : ℚ) / 5797) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((12288 : ℚ) / 5797) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((12288 : ℚ) / 5797) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((12288 : ℚ) / 5797) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]




open Finset

set_option maxHeartbeats 6400000 in
theorem w20gapA_qd_PV_b2_q37 {M q D D' : ℕ} (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDmem : D ∈ (M * q).properDivisors) (hgt : 100000000 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({3, 7, 11, 13, 17} : Finset ℕ)) (hqmem : q ∈ w12QsA)
    (hb3 : ¬ D.factorization 3 ≤ 1) (hqeq : q = 37) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + Real.sqrt (41 * (D : ℝ) / 30) ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  obtain ⟨hq, hqnM, hqodd, hM0, hModd, hdef, hIlow, hIhi⟩ := hadm
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDdvdMq : D ∣ M * q := (Nat.mem_properDivisors.mp hDmem).1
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
  have hsuppD : D.primeFactors = insert q ({3, 7, 11, 13, 17} : Finset ℕ) := by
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
  have hfD3 : 1 ≤ D.factorization 3 := by
    rw [hexpD 3 (haqD 3 (by decide))]
    exact hf3
  have hfD7 : 1 ≤ D.factorization 7 := by
    rw [hexpD 7 (haqD 7 (by decide))]
    exact hf7
  have hfD11 : 1 ≤ D.factorization 11 := by
    rw [hexpD 11 (haqD 11 (by decide))]
    exact hf11
  have hfD13 : 1 ≤ D.factorization 13 := by
    rw [hexpD 13 (haqD 13 (by decide))]
    exact hf13
  have hfD17 : 1 ≤ D.factorization 17 := by
    rw [hexpD 17 (haqD 17 (by decide))]
    exact hf17
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  by_cases hMeq : M = D'
  · exfalso
    have hID : I D = I D' * (1 + 1 / (q : ℚ)) := by
      rw [w20_I_eq_prod hDne, w20_I_eq_prod hD'0, hsuppD, hS', Finset.prod_insert hqPV]
      have hprod : (∏ p ∈ ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (D.factorization p + 1), (1 / (p : ℚ)) ^ k) =
          ∏ p ∈ ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (D'.factorization p + 1), (1 / (p : ℚ)) ^ k := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [hexpD p (haqD p hp)]
      rw [hprod, hbq]
      have hsum2 : (∑ k ∈ Finset.range (1 + 1), (1 / (q : ℚ)) ^ k) = 1 + 1 / (q : ℚ) := by
        norm_num [Finset.sum_range_succ]
      rw [hsum2]
      ring
    have hIlow' : (2 * (q : ℚ)) / ((q : ℚ) + 1) < I D' := by
      rw [← hMeq]
      exact hIlow
    have h2 : I D' * (1 + 1 / (q : ℚ)) < 2 := by
      rw [← hID]
      exact hIlt2
    have h3 : I D' < (2 * (q : ℚ)) / ((q : ℚ) + 1) := by
      have hqposQ : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq.pos
      rw [lt_div_iff₀ (by positivity : (0 : ℚ) < (q : ℚ) + 1)]
      have heq : I D' * ((q : ℚ) + 1) = (q : ℚ) * (I D' * (1 + 1 / (q : ℚ))) := by
        field_simp
      rw [heq]
      have hlt := mul_lt_mul_of_pos_left h2 hqposQ
      linarith [hlt]
    linarith [hIlow', h3]
  obtain ⟨p, hpMne⟩ : ∃ p, M.factorization p ≠ D'.factorization p := by
    by_contra hc
    push_neg at hc
    exact hMeq (Nat.eq_of_factorization_eq hMne hD'0 hc)
  have hple : D'.factorization p ≤ M.factorization p :=
    (Nat.factorization_le_iff_dvd hD'0 hMne).mpr hD'dvdM p
  have hpgt : D'.factorization p < M.factorization p :=
    lt_of_le_of_ne hple (fun h => hpMne h.symm)
  have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := by
    have hmem : p ∈ M.primeFactors := by
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr (ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hpgt))
    rwa [w20_betaA_supp hβ hpmax hModd hM0] at hmem
  subst hqeq
  have hfL3 : 2 ≤ D'.factorization 3 := by
    have h2 := hexpD 3 (haqD 3 (by decide))
    omega
  · have htD : (((14592 : ℚ) / 6919) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 37 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 37
          exact le_of_eq hbq.symm
        · show (2 : ℕ) ≤ D.factorization 3
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hfL3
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
      have heval : (∏ p ∈ insert 37 ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 37 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((14592 : ℚ) / 6919) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
    rcases hpPV with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have h2 : (2 : ℚ) ≤ (((14592 : ℚ) / 6919) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((14592 : ℚ) / 6919) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((14592 : ℚ) / 6919) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((14592 : ℚ) / 6919) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((14592 : ℚ) / 6919) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]




open Finset

set_option maxHeartbeats 6400000 in
theorem w20gapA_qd_PV_b2_q41 {M q D D' : ℕ} (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDmem : D ∈ (M * q).properDivisors) (hgt : 100000000 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({3, 7, 11, 13, 17} : Finset ℕ)) (hqmem : q ∈ w12QsA)
    (hb3 : ¬ D.factorization 3 ≤ 1) (hqeq : q = 41) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + Real.sqrt (41 * (D : ℝ) / 30) ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  obtain ⟨hq, hqnM, hqodd, hM0, hModd, hdef, hIlow, hIhi⟩ := hadm
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDdvdMq : D ∣ M * q := (Nat.mem_properDivisors.mp hDmem).1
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
  have hsuppD : D.primeFactors = insert q ({3, 7, 11, 13, 17} : Finset ℕ) := by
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
  have hfD3 : 1 ≤ D.factorization 3 := by
    rw [hexpD 3 (haqD 3 (by decide))]
    exact hf3
  have hfD7 : 1 ≤ D.factorization 7 := by
    rw [hexpD 7 (haqD 7 (by decide))]
    exact hf7
  have hfD11 : 1 ≤ D.factorization 11 := by
    rw [hexpD 11 (haqD 11 (by decide))]
    exact hf11
  have hfD13 : 1 ≤ D.factorization 13 := by
    rw [hexpD 13 (haqD 13 (by decide))]
    exact hf13
  have hfD17 : 1 ≤ D.factorization 17 := by
    rw [hexpD 17 (haqD 17 (by decide))]
    exact hf17
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  by_cases hMeq : M = D'
  · exfalso
    have hID : I D = I D' * (1 + 1 / (q : ℚ)) := by
      rw [w20_I_eq_prod hDne, w20_I_eq_prod hD'0, hsuppD, hS', Finset.prod_insert hqPV]
      have hprod : (∏ p ∈ ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (D.factorization p + 1), (1 / (p : ℚ)) ^ k) =
          ∏ p ∈ ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (D'.factorization p + 1), (1 / (p : ℚ)) ^ k := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [hexpD p (haqD p hp)]
      rw [hprod, hbq]
      have hsum2 : (∑ k ∈ Finset.range (1 + 1), (1 / (q : ℚ)) ^ k) = 1 + 1 / (q : ℚ) := by
        norm_num [Finset.sum_range_succ]
      rw [hsum2]
      ring
    have hIlow' : (2 * (q : ℚ)) / ((q : ℚ) + 1) < I D' := by
      rw [← hMeq]
      exact hIlow
    have h2 : I D' * (1 + 1 / (q : ℚ)) < 2 := by
      rw [← hID]
      exact hIlt2
    have h3 : I D' < (2 * (q : ℚ)) / ((q : ℚ) + 1) := by
      have hqposQ : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq.pos
      rw [lt_div_iff₀ (by positivity : (0 : ℚ) < (q : ℚ) + 1)]
      have heq : I D' * ((q : ℚ) + 1) = (q : ℚ) * (I D' * (1 + 1 / (q : ℚ))) := by
        field_simp
      rw [heq]
      have hlt := mul_lt_mul_of_pos_left h2 hqposQ
      linarith [hlt]
    linarith [hIlow', h3]
  obtain ⟨p, hpMne⟩ : ∃ p, M.factorization p ≠ D'.factorization p := by
    by_contra hc
    push_neg at hc
    exact hMeq (Nat.eq_of_factorization_eq hMne hD'0 hc)
  have hple : D'.factorization p ≤ M.factorization p :=
    (Nat.factorization_le_iff_dvd hD'0 hMne).mpr hD'dvdM p
  have hpgt : D'.factorization p < M.factorization p :=
    lt_of_le_of_ne hple (fun h => hpMne h.symm)
  have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := by
    have hmem : p ∈ M.primeFactors := by
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr (ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hpgt))
    rwa [w20_betaA_supp hβ hpmax hModd hM0] at hmem
  subst hqeq
  have hfL3 : 2 ≤ D'.factorization 3 := by
    have h2 := hexpD 3 (haqD 3 (by decide))
    omega
  · have htD : (((16128 : ℚ) / 7667) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 41 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 41
          exact le_of_eq hbq.symm
        · show (2 : ℕ) ≤ D.factorization 3
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hfL3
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
      have heval : (∏ p ∈ insert 41 ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 41 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((16128 : ℚ) / 7667) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
    rcases hpPV with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have h2 : (2 : ℚ) ≤ (((16128 : ℚ) / 7667) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((16128 : ℚ) / 7667) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((16128 : ℚ) / 7667) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((16128 : ℚ) / 7667) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((16128 : ℚ) / 7667) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]




open Finset

set_option maxHeartbeats 6400000 in
theorem w20gapA_qd_PV_b2_q43 {M q D D' : ℕ} (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDmem : D ∈ (M * q).properDivisors) (hgt : 100000000 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({3, 7, 11, 13, 17} : Finset ℕ)) (hqmem : q ∈ w12QsA)
    (hb3 : ¬ D.factorization 3 ≤ 1) (hqeq : q = 43) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + Real.sqrt (41 * (D : ℝ) / 30) ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  obtain ⟨hq, hqnM, hqodd, hM0, hModd, hdef, hIlow, hIhi⟩ := hadm
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDdvdMq : D ∣ M * q := (Nat.mem_properDivisors.mp hDmem).1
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
  have hsuppD : D.primeFactors = insert q ({3, 7, 11, 13, 17} : Finset ℕ) := by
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
  have hfD3 : 1 ≤ D.factorization 3 := by
    rw [hexpD 3 (haqD 3 (by decide))]
    exact hf3
  have hfD7 : 1 ≤ D.factorization 7 := by
    rw [hexpD 7 (haqD 7 (by decide))]
    exact hf7
  have hfD11 : 1 ≤ D.factorization 11 := by
    rw [hexpD 11 (haqD 11 (by decide))]
    exact hf11
  have hfD13 : 1 ≤ D.factorization 13 := by
    rw [hexpD 13 (haqD 13 (by decide))]
    exact hf13
  have hfD17 : 1 ≤ D.factorization 17 := by
    rw [hexpD 17 (haqD 17 (by decide))]
    exact hf17
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  by_cases hMeq : M = D'
  · exfalso
    have hID : I D = I D' * (1 + 1 / (q : ℚ)) := by
      rw [w20_I_eq_prod hDne, w20_I_eq_prod hD'0, hsuppD, hS', Finset.prod_insert hqPV]
      have hprod : (∏ p ∈ ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (D.factorization p + 1), (1 / (p : ℚ)) ^ k) =
          ∏ p ∈ ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (D'.factorization p + 1), (1 / (p : ℚ)) ^ k := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [hexpD p (haqD p hp)]
      rw [hprod, hbq]
      have hsum2 : (∑ k ∈ Finset.range (1 + 1), (1 / (q : ℚ)) ^ k) = 1 + 1 / (q : ℚ) := by
        norm_num [Finset.sum_range_succ]
      rw [hsum2]
      ring
    have hIlow' : (2 * (q : ℚ)) / ((q : ℚ) + 1) < I D' := by
      rw [← hMeq]
      exact hIlow
    have h2 : I D' * (1 + 1 / (q : ℚ)) < 2 := by
      rw [← hID]
      exact hIlt2
    have h3 : I D' < (2 * (q : ℚ)) / ((q : ℚ) + 1) := by
      have hqposQ : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq.pos
      rw [lt_div_iff₀ (by positivity : (0 : ℚ) < (q : ℚ) + 1)]
      have heq : I D' * ((q : ℚ) + 1) = (q : ℚ) * (I D' * (1 + 1 / (q : ℚ))) := by
        field_simp
      rw [heq]
      have hlt := mul_lt_mul_of_pos_left h2 hqposQ
      linarith [hlt]
    linarith [hIlow', h3]
  obtain ⟨p, hpMne⟩ : ∃ p, M.factorization p ≠ D'.factorization p := by
    by_contra hc
    push_neg at hc
    exact hMeq (Nat.eq_of_factorization_eq hMne hD'0 hc)
  have hple : D'.factorization p ≤ M.factorization p :=
    (Nat.factorization_le_iff_dvd hD'0 hMne).mpr hD'dvdM p
  have hpgt : D'.factorization p < M.factorization p :=
    lt_of_le_of_ne hple (fun h => hpMne h.symm)
  have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := by
    have hmem : p ∈ M.primeFactors := by
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr (ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hpgt))
    rwa [w20_betaA_supp hβ hpmax hModd hM0] at hmem
  subst hqeq
  have hfL3 : 2 ≤ D'.factorization 3 := by
    have h2 := hexpD 3 (haqD 3 (by decide))
    omega
  · have htD : (((1536 : ℚ) / 731) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 43 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 43
          exact le_of_eq hbq.symm
        · show (2 : ℕ) ≤ D.factorization 3
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hfL3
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
      have heval : (∏ p ∈ insert 43 ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 43 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((1536 : ℚ) / 731) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
    rcases hpPV with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have h2 : (2 : ℚ) ≤ (((1536 : ℚ) / 731) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((1536 : ℚ) / 731) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((1536 : ℚ) / 731) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((1536 : ℚ) / 731) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((1536 : ℚ) / 731) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]




open Finset

set_option maxHeartbeats 6400000 in
theorem w20gapA_qd_PV_b2_q47 {M q D D' : ℕ} (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDmem : D ∈ (M * q).properDivisors) (hgt : 100000000 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({3, 7, 11, 13, 17} : Finset ℕ)) (hqmem : q ∈ w12QsA)
    (hb3 : ¬ D.factorization 3 ≤ 1) (hqeq : q = 47) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + Real.sqrt (41 * (D : ℝ) / 30) ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  obtain ⟨hq, hqnM, hqodd, hM0, hModd, hdef, hIlow, hIhi⟩ := hadm
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDdvdMq : D ∣ M * q := (Nat.mem_properDivisors.mp hDmem).1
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
  have hsuppD : D.primeFactors = insert q ({3, 7, 11, 13, 17} : Finset ℕ) := by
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
  have hfD3 : 1 ≤ D.factorization 3 := by
    rw [hexpD 3 (haqD 3 (by decide))]
    exact hf3
  have hfD7 : 1 ≤ D.factorization 7 := by
    rw [hexpD 7 (haqD 7 (by decide))]
    exact hf7
  have hfD11 : 1 ≤ D.factorization 11 := by
    rw [hexpD 11 (haqD 11 (by decide))]
    exact hf11
  have hfD13 : 1 ≤ D.factorization 13 := by
    rw [hexpD 13 (haqD 13 (by decide))]
    exact hf13
  have hfD17 : 1 ≤ D.factorization 17 := by
    rw [hexpD 17 (haqD 17 (by decide))]
    exact hf17
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  by_cases hMeq : M = D'
  · exfalso
    have hID : I D = I D' * (1 + 1 / (q : ℚ)) := by
      rw [w20_I_eq_prod hDne, w20_I_eq_prod hD'0, hsuppD, hS', Finset.prod_insert hqPV]
      have hprod : (∏ p ∈ ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (D.factorization p + 1), (1 / (p : ℚ)) ^ k) =
          ∏ p ∈ ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (D'.factorization p + 1), (1 / (p : ℚ)) ^ k := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [hexpD p (haqD p hp)]
      rw [hprod, hbq]
      have hsum2 : (∑ k ∈ Finset.range (1 + 1), (1 / (q : ℚ)) ^ k) = 1 + 1 / (q : ℚ) := by
        norm_num [Finset.sum_range_succ]
      rw [hsum2]
      ring
    have hIlow' : (2 * (q : ℚ)) / ((q : ℚ) + 1) < I D' := by
      rw [← hMeq]
      exact hIlow
    have h2 : I D' * (1 + 1 / (q : ℚ)) < 2 := by
      rw [← hID]
      exact hIlt2
    have h3 : I D' < (2 * (q : ℚ)) / ((q : ℚ) + 1) := by
      have hqposQ : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq.pos
      rw [lt_div_iff₀ (by positivity : (0 : ℚ) < (q : ℚ) + 1)]
      have heq : I D' * ((q : ℚ) + 1) = (q : ℚ) * (I D' * (1 + 1 / (q : ℚ))) := by
        field_simp
      rw [heq]
      have hlt := mul_lt_mul_of_pos_left h2 hqposQ
      linarith [hlt]
    linarith [hIlow', h3]
  obtain ⟨p, hpMne⟩ : ∃ p, M.factorization p ≠ D'.factorization p := by
    by_contra hc
    push_neg at hc
    exact hMeq (Nat.eq_of_factorization_eq hMne hD'0 hc)
  have hple : D'.factorization p ≤ M.factorization p :=
    (Nat.factorization_le_iff_dvd hD'0 hMne).mpr hD'dvdM p
  have hpgt : D'.factorization p < M.factorization p :=
    lt_of_le_of_ne hple (fun h => hpMne h.symm)
  have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := by
    have hmem : p ∈ M.primeFactors := by
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr (ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hpgt))
    rwa [w20_betaA_supp hβ hpmax hModd hM0] at hmem
  subst hqeq
  have hfL3 : 2 ≤ D'.factorization 3 := by
    have h2 := hexpD 3 (haqD 3 (by decide))
    omega
  · have htD : (((18432 : ℚ) / 8789) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 47 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 47
          exact le_of_eq hbq.symm
        · show (2 : ℕ) ≤ D.factorization 3
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hfL3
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
      have heval : (∏ p ∈ insert 47 ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 47 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((18432 : ℚ) / 8789) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
    rcases hpPV with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have h2 : (2 : ℚ) ≤ (((18432 : ℚ) / 8789) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((18432 : ℚ) / 8789) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((18432 : ℚ) / 8789) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((18432 : ℚ) / 8789) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((18432 : ℚ) / 8789) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]




open Finset

set_option maxHeartbeats 6400000 in
theorem w20gapA_qd_PV_b2_q5 {M q D D' : ℕ} (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDmem : D ∈ (M * q).properDivisors) (hgt : 100000000 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({3, 7, 11, 13, 17} : Finset ℕ)) (hqmem : q ∈ w12QsA)
    (hb3 : ¬ D.factorization 3 ≤ 1) (hqeq : q = 5) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + Real.sqrt (41 * (D : ℝ) / 30) ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  obtain ⟨hq, hqnM, hqodd, hM0, hModd, hdef, hIlow, hIhi⟩ := hadm
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDdvdMq : D ∣ M * q := (Nat.mem_properDivisors.mp hDmem).1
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
  have hsuppD : D.primeFactors = insert q ({3, 7, 11, 13, 17} : Finset ℕ) := by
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
  have hfD3 : 1 ≤ D.factorization 3 := by
    rw [hexpD 3 (haqD 3 (by decide))]
    exact hf3
  have hfD7 : 1 ≤ D.factorization 7 := by
    rw [hexpD 7 (haqD 7 (by decide))]
    exact hf7
  have hfD11 : 1 ≤ D.factorization 11 := by
    rw [hexpD 11 (haqD 11 (by decide))]
    exact hf11
  have hfD13 : 1 ≤ D.factorization 13 := by
    rw [hexpD 13 (haqD 13 (by decide))]
    exact hf13
  have hfD17 : 1 ≤ D.factorization 17 := by
    rw [hexpD 17 (haqD 17 (by decide))]
    exact hf17
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  by_cases hMeq : M = D'
  · exfalso
    have hID : I D = I D' * (1 + 1 / (q : ℚ)) := by
      rw [w20_I_eq_prod hDne, w20_I_eq_prod hD'0, hsuppD, hS', Finset.prod_insert hqPV]
      have hprod : (∏ p ∈ ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (D.factorization p + 1), (1 / (p : ℚ)) ^ k) =
          ∏ p ∈ ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (D'.factorization p + 1), (1 / (p : ℚ)) ^ k := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [hexpD p (haqD p hp)]
      rw [hprod, hbq]
      have hsum2 : (∑ k ∈ Finset.range (1 + 1), (1 / (q : ℚ)) ^ k) = 1 + 1 / (q : ℚ) := by
        norm_num [Finset.sum_range_succ]
      rw [hsum2]
      ring
    have hIlow' : (2 * (q : ℚ)) / ((q : ℚ) + 1) < I D' := by
      rw [← hMeq]
      exact hIlow
    have h2 : I D' * (1 + 1 / (q : ℚ)) < 2 := by
      rw [← hID]
      exact hIlt2
    have h3 : I D' < (2 * (q : ℚ)) / ((q : ℚ) + 1) := by
      have hqposQ : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq.pos
      rw [lt_div_iff₀ (by positivity : (0 : ℚ) < (q : ℚ) + 1)]
      have heq : I D' * ((q : ℚ) + 1) = (q : ℚ) * (I D' * (1 + 1 / (q : ℚ))) := by
        field_simp
      rw [heq]
      have hlt := mul_lt_mul_of_pos_left h2 hqposQ
      linarith [hlt]
    linarith [hIlow', h3]
  obtain ⟨p, hpMne⟩ : ∃ p, M.factorization p ≠ D'.factorization p := by
    by_contra hc
    push_neg at hc
    exact hMeq (Nat.eq_of_factorization_eq hMne hD'0 hc)
  have hple : D'.factorization p ≤ M.factorization p :=
    (Nat.factorization_le_iff_dvd hD'0 hMne).mpr hD'dvdM p
  have hpgt : D'.factorization p < M.factorization p :=
    lt_of_le_of_ne hple (fun h => hpMne h.symm)
  have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := by
    have hmem : p ∈ M.primeFactors := by
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr (ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hpgt))
    rwa [w20_betaA_supp hβ hpmax hModd hM0] at hmem
  subst hqeq
  have hfL3 : 2 ≤ D'.factorization 3 := by
    have h2 := hexpD 3 (haqD 3 (by decide))
    omega
  · have htD : (((2304 : ℚ) / 935) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 5 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 5
          exact le_of_eq hbq.symm
        · show (2 : ℕ) ≤ D.factorization 3
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hfL3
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
      have heval : (∏ p ∈ insert 5 ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 5 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((2304 : ℚ) / 935) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
    rcases hpPV with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have h2 : (2 : ℚ) ≤ (((2304 : ℚ) / 935) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((2304 : ℚ) / 935) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((2304 : ℚ) / 935) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((2304 : ℚ) / 935) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((2304 : ℚ) / 935) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]




open Finset

set_option maxHeartbeats 6400000 in
theorem w20gapA_qd_PV_b2_q53 {M q D D' : ℕ} (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDmem : D ∈ (M * q).properDivisors) (hgt : 100000000 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({3, 7, 11, 13, 17} : Finset ℕ)) (hqmem : q ∈ w12QsA)
    (hb3 : ¬ D.factorization 3 ≤ 1) (hqeq : q = 53) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + Real.sqrt (41 * (D : ℝ) / 30) ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  obtain ⟨hq, hqnM, hqodd, hM0, hModd, hdef, hIlow, hIhi⟩ := hadm
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDdvdMq : D ∣ M * q := (Nat.mem_properDivisors.mp hDmem).1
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
  have hsuppD : D.primeFactors = insert q ({3, 7, 11, 13, 17} : Finset ℕ) := by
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
  have hfD3 : 1 ≤ D.factorization 3 := by
    rw [hexpD 3 (haqD 3 (by decide))]
    exact hf3
  have hfD7 : 1 ≤ D.factorization 7 := by
    rw [hexpD 7 (haqD 7 (by decide))]
    exact hf7
  have hfD11 : 1 ≤ D.factorization 11 := by
    rw [hexpD 11 (haqD 11 (by decide))]
    exact hf11
  have hfD13 : 1 ≤ D.factorization 13 := by
    rw [hexpD 13 (haqD 13 (by decide))]
    exact hf13
  have hfD17 : 1 ≤ D.factorization 17 := by
    rw [hexpD 17 (haqD 17 (by decide))]
    exact hf17
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  by_cases hMeq : M = D'
  · exfalso
    have hID : I D = I D' * (1 + 1 / (q : ℚ)) := by
      rw [w20_I_eq_prod hDne, w20_I_eq_prod hD'0, hsuppD, hS', Finset.prod_insert hqPV]
      have hprod : (∏ p ∈ ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (D.factorization p + 1), (1 / (p : ℚ)) ^ k) =
          ∏ p ∈ ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (D'.factorization p + 1), (1 / (p : ℚ)) ^ k := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [hexpD p (haqD p hp)]
      rw [hprod, hbq]
      have hsum2 : (∑ k ∈ Finset.range (1 + 1), (1 / (q : ℚ)) ^ k) = 1 + 1 / (q : ℚ) := by
        norm_num [Finset.sum_range_succ]
      rw [hsum2]
      ring
    have hIlow' : (2 * (q : ℚ)) / ((q : ℚ) + 1) < I D' := by
      rw [← hMeq]
      exact hIlow
    have h2 : I D' * (1 + 1 / (q : ℚ)) < 2 := by
      rw [← hID]
      exact hIlt2
    have h3 : I D' < (2 * (q : ℚ)) / ((q : ℚ) + 1) := by
      have hqposQ : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq.pos
      rw [lt_div_iff₀ (by positivity : (0 : ℚ) < (q : ℚ) + 1)]
      have heq : I D' * ((q : ℚ) + 1) = (q : ℚ) * (I D' * (1 + 1 / (q : ℚ))) := by
        field_simp
      rw [heq]
      have hlt := mul_lt_mul_of_pos_left h2 hqposQ
      linarith [hlt]
    linarith [hIlow', h3]
  obtain ⟨p, hpMne⟩ : ∃ p, M.factorization p ≠ D'.factorization p := by
    by_contra hc
    push_neg at hc
    exact hMeq (Nat.eq_of_factorization_eq hMne hD'0 hc)
  have hple : D'.factorization p ≤ M.factorization p :=
    (Nat.factorization_le_iff_dvd hD'0 hMne).mpr hD'dvdM p
  have hpgt : D'.factorization p < M.factorization p :=
    lt_of_le_of_ne hple (fun h => hpMne h.symm)
  have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := by
    have hmem : p ∈ M.primeFactors := by
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr (ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hpgt))
    rwa [w20_betaA_supp hβ hpmax hModd hM0] at hmem
  subst hqeq
  have hfL3 : 2 ≤ D'.factorization 3 := by
    have h2 := hexpD 3 (haqD 3 (by decide))
    omega
  · have htD : (((20736 : ℚ) / 9911) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 53 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 53
          exact le_of_eq hbq.symm
        · show (2 : ℕ) ≤ D.factorization 3
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hfL3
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
      have heval : (∏ p ∈ insert 53 ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 53 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((20736 : ℚ) / 9911) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
    rcases hpPV with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have h2 : (2 : ℚ) ≤ (((20736 : ℚ) / 9911) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((20736 : ℚ) / 9911) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((20736 : ℚ) / 9911) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((20736 : ℚ) / 9911) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((20736 : ℚ) / 9911) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]




open Finset

set_option maxHeartbeats 6400000 in
theorem w20gapA_qd_PV_b2_q59 {M q D D' : ℕ} (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDmem : D ∈ (M * q).properDivisors) (hgt : 100000000 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({3, 7, 11, 13, 17} : Finset ℕ)) (hqmem : q ∈ w12QsA)
    (hb3 : ¬ D.factorization 3 ≤ 1) (hqeq : q = 59) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + Real.sqrt (41 * (D : ℝ) / 30) ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  obtain ⟨hq, hqnM, hqodd, hM0, hModd, hdef, hIlow, hIhi⟩ := hadm
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDdvdMq : D ∣ M * q := (Nat.mem_properDivisors.mp hDmem).1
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
  have hsuppD : D.primeFactors = insert q ({3, 7, 11, 13, 17} : Finset ℕ) := by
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
  have hfD3 : 1 ≤ D.factorization 3 := by
    rw [hexpD 3 (haqD 3 (by decide))]
    exact hf3
  have hfD7 : 1 ≤ D.factorization 7 := by
    rw [hexpD 7 (haqD 7 (by decide))]
    exact hf7
  have hfD11 : 1 ≤ D.factorization 11 := by
    rw [hexpD 11 (haqD 11 (by decide))]
    exact hf11
  have hfD13 : 1 ≤ D.factorization 13 := by
    rw [hexpD 13 (haqD 13 (by decide))]
    exact hf13
  have hfD17 : 1 ≤ D.factorization 17 := by
    rw [hexpD 17 (haqD 17 (by decide))]
    exact hf17
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  by_cases hMeq : M = D'
  · exfalso
    have hID : I D = I D' * (1 + 1 / (q : ℚ)) := by
      rw [w20_I_eq_prod hDne, w20_I_eq_prod hD'0, hsuppD, hS', Finset.prod_insert hqPV]
      have hprod : (∏ p ∈ ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (D.factorization p + 1), (1 / (p : ℚ)) ^ k) =
          ∏ p ∈ ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (D'.factorization p + 1), (1 / (p : ℚ)) ^ k := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [hexpD p (haqD p hp)]
      rw [hprod, hbq]
      have hsum2 : (∑ k ∈ Finset.range (1 + 1), (1 / (q : ℚ)) ^ k) = 1 + 1 / (q : ℚ) := by
        norm_num [Finset.sum_range_succ]
      rw [hsum2]
      ring
    have hIlow' : (2 * (q : ℚ)) / ((q : ℚ) + 1) < I D' := by
      rw [← hMeq]
      exact hIlow
    have h2 : I D' * (1 + 1 / (q : ℚ)) < 2 := by
      rw [← hID]
      exact hIlt2
    have h3 : I D' < (2 * (q : ℚ)) / ((q : ℚ) + 1) := by
      have hqposQ : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq.pos
      rw [lt_div_iff₀ (by positivity : (0 : ℚ) < (q : ℚ) + 1)]
      have heq : I D' * ((q : ℚ) + 1) = (q : ℚ) * (I D' * (1 + 1 / (q : ℚ))) := by
        field_simp
      rw [heq]
      have hlt := mul_lt_mul_of_pos_left h2 hqposQ
      linarith [hlt]
    linarith [hIlow', h3]
  obtain ⟨p, hpMne⟩ : ∃ p, M.factorization p ≠ D'.factorization p := by
    by_contra hc
    push_neg at hc
    exact hMeq (Nat.eq_of_factorization_eq hMne hD'0 hc)
  have hple : D'.factorization p ≤ M.factorization p :=
    (Nat.factorization_le_iff_dvd hD'0 hMne).mpr hD'dvdM p
  have hpgt : D'.factorization p < M.factorization p :=
    lt_of_le_of_ne hple (fun h => hpMne h.symm)
  have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := by
    have hmem : p ∈ M.primeFactors := by
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr (ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hpgt))
    rwa [w20_betaA_supp hβ hpmax hModd hM0] at hmem
  subst hqeq
  have hfL3 : 2 ≤ D'.factorization 3 := by
    have h2 := hexpD 3 (haqD 3 (by decide))
    omega
  · have htD : (((23040 : ℚ) / 11033) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 59 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 59
          exact le_of_eq hbq.symm
        · show (2 : ℕ) ≤ D.factorization 3
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hfL3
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
      have heval : (∏ p ∈ insert 59 ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 59 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((23040 : ℚ) / 11033) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
    rcases hpPV with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have h2 : (2 : ℚ) ≤ (((23040 : ℚ) / 11033) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((23040 : ℚ) / 11033) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((23040 : ℚ) / 11033) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((23040 : ℚ) / 11033) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((23040 : ℚ) / 11033) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]




open Finset

set_option maxHeartbeats 6400000 in
theorem w20gapA_qd_PV_b2_q61 {M q D D' : ℕ} (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDmem : D ∈ (M * q).properDivisors) (hgt : 100000000 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({3, 7, 11, 13, 17} : Finset ℕ)) (hqmem : q ∈ w12QsA)
    (hb3 : ¬ D.factorization 3 ≤ 1) (hqeq : q = 61) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + Real.sqrt (41 * (D : ℝ) / 30) ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  obtain ⟨hq, hqnM, hqodd, hM0, hModd, hdef, hIlow, hIhi⟩ := hadm
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDdvdMq : D ∣ M * q := (Nat.mem_properDivisors.mp hDmem).1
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
  have hsuppD : D.primeFactors = insert q ({3, 7, 11, 13, 17} : Finset ℕ) := by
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
  have hfD3 : 1 ≤ D.factorization 3 := by
    rw [hexpD 3 (haqD 3 (by decide))]
    exact hf3
  have hfD7 : 1 ≤ D.factorization 7 := by
    rw [hexpD 7 (haqD 7 (by decide))]
    exact hf7
  have hfD11 : 1 ≤ D.factorization 11 := by
    rw [hexpD 11 (haqD 11 (by decide))]
    exact hf11
  have hfD13 : 1 ≤ D.factorization 13 := by
    rw [hexpD 13 (haqD 13 (by decide))]
    exact hf13
  have hfD17 : 1 ≤ D.factorization 17 := by
    rw [hexpD 17 (haqD 17 (by decide))]
    exact hf17
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  by_cases hMeq : M = D'
  · exfalso
    have hID : I D = I D' * (1 + 1 / (q : ℚ)) := by
      rw [w20_I_eq_prod hDne, w20_I_eq_prod hD'0, hsuppD, hS', Finset.prod_insert hqPV]
      have hprod : (∏ p ∈ ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (D.factorization p + 1), (1 / (p : ℚ)) ^ k) =
          ∏ p ∈ ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (D'.factorization p + 1), (1 / (p : ℚ)) ^ k := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [hexpD p (haqD p hp)]
      rw [hprod, hbq]
      have hsum2 : (∑ k ∈ Finset.range (1 + 1), (1 / (q : ℚ)) ^ k) = 1 + 1 / (q : ℚ) := by
        norm_num [Finset.sum_range_succ]
      rw [hsum2]
      ring
    have hIlow' : (2 * (q : ℚ)) / ((q : ℚ) + 1) < I D' := by
      rw [← hMeq]
      exact hIlow
    have h2 : I D' * (1 + 1 / (q : ℚ)) < 2 := by
      rw [← hID]
      exact hIlt2
    have h3 : I D' < (2 * (q : ℚ)) / ((q : ℚ) + 1) := by
      have hqposQ : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq.pos
      rw [lt_div_iff₀ (by positivity : (0 : ℚ) < (q : ℚ) + 1)]
      have heq : I D' * ((q : ℚ) + 1) = (q : ℚ) * (I D' * (1 + 1 / (q : ℚ))) := by
        field_simp
      rw [heq]
      have hlt := mul_lt_mul_of_pos_left h2 hqposQ
      linarith [hlt]
    linarith [hIlow', h3]
  obtain ⟨p, hpMne⟩ : ∃ p, M.factorization p ≠ D'.factorization p := by
    by_contra hc
    push_neg at hc
    exact hMeq (Nat.eq_of_factorization_eq hMne hD'0 hc)
  have hple : D'.factorization p ≤ M.factorization p :=
    (Nat.factorization_le_iff_dvd hD'0 hMne).mpr hD'dvdM p
  have hpgt : D'.factorization p < M.factorization p :=
    lt_of_le_of_ne hple (fun h => hpMne h.symm)
  have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := by
    have hmem : p ∈ M.primeFactors := by
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr (ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hpgt))
    rwa [w20_betaA_supp hβ hpmax hModd hM0] at hmem
  subst hqeq
  have hfL3 : 2 ≤ D'.factorization 3 := by
    have h2 := hexpD 3 (haqD 3 (by decide))
    omega
  · have htD : (((23808 : ℚ) / 11407) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 61 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 61
          exact le_of_eq hbq.symm
        · show (2 : ℕ) ≤ D.factorization 3
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hfL3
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
      have heval : (∏ p ∈ insert 61 ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 61 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((23808 : ℚ) / 11407) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
    rcases hpPV with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have h2 : (2 : ℚ) ≤ (((23808 : ℚ) / 11407) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((23808 : ℚ) / 11407) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((23808 : ℚ) / 11407) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((23808 : ℚ) / 11407) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((23808 : ℚ) / 11407) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]

end Erdos470
