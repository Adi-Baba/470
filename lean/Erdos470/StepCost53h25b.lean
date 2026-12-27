import Erdos470.StepCost53h0
import Erdos470.StepCost53h6
import Erdos470.StepCost53h25
import Mathlib.Tactic

namespace Erdos470



open Finset

set_option maxHeartbeats 25600000 in
theorem w20gapB_qd_PV_b2_q7 {M q D D' : ℕ} (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaB M) (hDmem : D ∈ (M * q).properDivisors) (hgt : 100000000 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({3, 11, 17, 19, 23} : Finset ℕ)) (hqmem : q ∈ w12QsB)
    (hb3 : ¬ D.factorization 3 ≤ 1) (hqeq : q = 7) :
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
  have hsuppD : D.primeFactors = insert q ({3, 11, 17, 19, 23} : Finset ℕ) := by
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
  have hf23 : 1 ≤ D'.factorization 23 := by
    have hmem : 23 ∈ D'.primeFactors := by rw [hS']; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd23 : 23 ∣ D' := by
    have h1 : (23 : ℕ) ^ 1 ∣ D' := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hD'0).mpr hf23
    simpa using h1
  have hdvdD23 : 23 ∣ D := dvd_trans hdvd23 hdvdD2D
  have hfD3 : 1 ≤ D.factorization 3 := by
    rw [hexpD 3 (haqD 3 (by decide))]
    exact hf3
  have hfD11 : 1 ≤ D.factorization 11 := by
    rw [hexpD 11 (haqD 11 (by decide))]
    exact hf11
  have hfD17 : 1 ≤ D.factorization 17 := by
    rw [hexpD 17 (haqD 17 (by decide))]
    exact hf17
  have hfD19 : 1 ≤ D.factorization 19 := by
    rw [hexpD 19 (haqD 19 (by decide))]
    exact hf19
  have hfD23 : 1 ≤ D.factorization 23 := by
    rw [hexpD 23 (haqD 23 (by decide))]
    exact hf23
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  by_cases hMeq : M = D'
  · exfalso
    have hID : I D = I D' * (1 + 1 / (q : ℚ)) := by
      rw [w20_I_eq_prod hDne, w20_I_eq_prod hD'0, hsuppD, hS', Finset.prod_insert hqPV]
      have hprod : (∏ p ∈ ({3, 11, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (D.factorization p + 1), (1 / (p : ℚ)) ^ k) =
          ∏ p ∈ ({3, 11, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (D'.factorization p + 1), (1 / (p : ℚ)) ^ k := by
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
  have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    have hmem : p ∈ M.primeFactors := by
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr (ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hpgt))
    rwa [w20_betaB_supp hβ hpmax hModd hM0] at hmem
  subst hqeq
  have hfL3 : 2 ≤ D'.factorization 3 := by
    have h2 := hexpD 3 (haqD 3 (by decide))
    omega
  · have htD : (((1198080 : ℚ) / 572033) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 7 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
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
          exact hf19
        · show (1 : ℕ) ≤ D.factorization 23
          rw [hexpD 23 (haqD 23 (by decide))]
          exact hf23)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 7 ({3, 11, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 7 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((1198080 : ℚ) / 572033) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
    rcases hpPV with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have h2 : (2 : ℚ) ≤ (((1198080 : ℚ) / 572033) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((1198080 : ℚ) / 572033) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((1198080 : ℚ) / 572033) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((1198080 : ℚ) / 572033) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((1198080 : ℚ) / 572033) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]

end Erdos470
