import Erdos470.StepCost53h0
import Erdos470.StepCost53h3
import Mathlib.Tactic

namespace Erdos470



open Finset

set_option maxHeartbeats 6400000 in
theorem w20gapA_qd_PV_b1_q43 {M q D D' : ℕ} (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDmem : D ∈ (M * q).properDivisors) (hgt : 100000000 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({3, 7, 11, 13, 17} : Finset ℕ)) (hqmem : q ∈ w12QsA)
    (hb3 : D.factorization 3 ≤ 1) (hqeq : q = 43) :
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
  have hb3eqD : D.factorization 3 = 1 := by omega
  · have htD : (((18432 : ℚ) / 9503) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 43 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 43
          exact le_of_eq hbq.symm
        · show (1 : ℕ) ≤ D.factorization 3
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hf3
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
      have heval : (∏ p ∈ insert 43 ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 43 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((18432 : ℚ) / 9503) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
    rcases hpPV with rfl | rfl | rfl | rfl | rfl
    · have hEdef : (w8Cofactor D 3) * 3 ^ D.factorization 3 = D :=
        Nat.div_mul_cancel (Nat.ordProj_dvd D 3)
      have hE0 : w8Cofactor D 3 ≠ 0 := by
        intro h0
        rw [h0] at hEdef
        simp at hEdef
        exact hDne hEdef.symm
      have hsuppE2 : (w8Cofactor D 3).primeFactors = (insert 43 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 3 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 3).primeFactors = ({7, 11, 13, 17, 43} : Finset ℕ) := by
        rw [hsuppE2]
        decide
      have hDEeq : D = 3 ^ D.factorization 3 * (w8Cofactor D 3) := by
        rw [mul_comm]
        exact (Nat.div_mul_cancel (Nat.ordProj_dvd D 3)).symm
      have hpE : ¬ 3 ∣ (w8Cofactor D 3) := by
        have h0 := w20_exp_cofactor_self (show Nat.Prime 3 by norm_num) hDne
        intro hdvd
        have hpos := (show Nat.Prime 3 by norm_num).factorization_pos_of_dvd hE0 hdvd
        omega
      have hexpMq : ∀ r : ℕ, (M * 43).factorization r = M.factorization r + (if 43 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (43 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 43 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (3 ^ (D.factorization 3 + 1) * (w8Cofactor D 3)).factorization r ≤
          (M * 43).factorization r := by
        intro r
        have hexp1 : ((3 ^ (D.factorization 3 + 1)) * (w8Cofactor D 3)).factorization r =
            (3 ^ (D.factorization 3 + 1)).factorization r + (w8Cofactor D 3).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (3 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 3
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 3, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (43 : ℕ) = 3 by norm_num), add_zero]
          have hDeq2 := hexpD 3 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 43 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 3 + 1), (1 / (3 : ℚ)) ^ k) *
          I (w8Cofactor D 3) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 3 ∈ insert 43 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
        congr 1
        apply Finset.prod_congr rfl
        intro r hr
        rw [Finset.mem_erase] at hr
        rw [w20_exp_cofactor_ne (by norm_num) hDne hr.1]
      have hfbound : (∑ k ∈ Finset.range (D.factorization 3 + 1), (1 / (3 : ℚ)) ^ k) ≤ (((4 : ℚ) / 3) : ℚ) := by
        rw [hb3eqD]
        norm_num [Finset.sum_range_succ]
      have hIEnn : (0 : ℚ) ≤ I (w8Cofactor D 3) := by
        unfold I
        positivity
      have htE : (((13824 : ℚ) / 9503) : ℚ) ≤ I (w8Cofactor D 3) := by
        have hle : (((18432 : ℚ) / 9503) : ℚ) ≤ (((4 : ℚ) / 3) : ℚ) * I (w8Cofactor D 3) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((13824 : ℚ) / 9503) : ℚ) = (((18432 : ℚ) / 9503) : ℚ) / (((4 : ℚ) / 3) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((4 : ℚ) / 3) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 3) (N := M * 43) (D := D) (E := w8Cofactor D 3)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 3) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 3).primeFactors, ∀ e ∈ (w8Cofactor D 3).divisors, e < 3 →
          e.factorization p ≤ w20Kappa 3 ({43} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 ({43} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 3 ({43} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 3 ({43} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 3 ({43} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 43 ≤ w20Kappa 3 ({43} : Finset ℕ) 43
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 43 ≤ (w8Cofactor D 3).factorization 43 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 43
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (43 : ℕ) ≠ 3 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => e < 3), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 11, 13, 17, 43} : Finset ℕ) (w20Kappa 3 ({43} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 3) (c := 3) (C := ({43} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((13824 : ℚ) / 9503) : ℚ) - w20Fprod ({7, 11, 13, 17, 43} : Finset ℕ) (w20Kappa 3 ({43} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => 3 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 3
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((18432 : ℚ) / 9503) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0031
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (3 : ℚ) * (D : ℚ) * ((((13824 : ℚ) / 9503) : ℚ) - w20Fprod ({7, 11, 13, 17, 43} : Finset ℕ) (w20Kappa 3 ({43} : Finset ℕ))) ≤
            (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (3 : ℚ) * (D : ℚ) * ((((13824 : ℚ) / 9503) : ℚ) - w20Fprod ({7, 11, 13, 17, 43} : Finset ℕ) (w20Kappa 3 ({43} : Finset ℕ))) ≤
              (3 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => 3 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((3 : ℚ) * ((((13824 : ℚ) / 9503) : ℚ) - w20Fprod ({7, 11, 13, 17, 43} : Finset ℕ) (w20Kappa 3 ({43} : Finset ℕ)))) =
            (3 : ℚ) * (D : ℚ) * ((((13824 : ℚ) / 9503) : ℚ) - w20Fprod ({7, 11, 13, 17, 43} : Finset ℕ) (w20Kappa 3 ({43} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((18432 : ℝ) / 9503) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((18432 : ℚ) / 9503) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((18432 : ℝ) / 9503))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((18432 : ℝ) / 9503)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((18432 : ℝ) / 9503)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((18432 : ℚ) / 9503) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hEdef : (w8Cofactor D 7) * 7 ^ D.factorization 7 = D :=
        Nat.div_mul_cancel (Nat.ordProj_dvd D 7)
      have hE0 : w8Cofactor D 7 ≠ 0 := by
        intro h0
        rw [h0] at hEdef
        simp at hEdef
        exact hDne hEdef.symm
      have hsuppE2 : (w8Cofactor D 7).primeFactors = (insert 43 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 7 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 7).primeFactors = ({3, 11, 13, 17, 43} : Finset ℕ) := by
        rw [hsuppE2]
        decide
      have hDEeq : D = 7 ^ D.factorization 7 * (w8Cofactor D 7) := by
        rw [mul_comm]
        exact (Nat.div_mul_cancel (Nat.ordProj_dvd D 7)).symm
      have hpE : ¬ 7 ∣ (w8Cofactor D 7) := by
        have h0 := w20_exp_cofactor_self (show Nat.Prime 7 by norm_num) hDne
        intro hdvd
        have hpos := (show Nat.Prime 7 by norm_num).factorization_pos_of_dvd hE0 hdvd
        omega
      have hexpMq : ∀ r : ℕ, (M * 43).factorization r = M.factorization r + (if 43 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (43 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 43 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (7 ^ (D.factorization 7 + 1) * (w8Cofactor D 7)).factorization r ≤
          (M * 43).factorization r := by
        intro r
        have hexp1 : ((7 ^ (D.factorization 7 + 1)) * (w8Cofactor D 7)).factorization r =
            (7 ^ (D.factorization 7 + 1)).factorization r + (w8Cofactor D 7).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (7 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 7
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 7, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (43 : ℕ) = 7 by norm_num), add_zero]
          have hDeq2 := hexpD 7 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 43 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 7 + 1), (1 / (7 : ℚ)) ^ k) *
          I (w8Cofactor D 7) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 7 ∈ insert 43 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
        congr 1
        apply Finset.prod_congr rfl
        intro r hr
        rw [Finset.mem_erase] at hr
        rw [w20_exp_cofactor_ne (by norm_num) hDne hr.1]
      have hfbound : (∑ k ∈ Finset.range (D.factorization 7 + 1), (1 / (7 : ℚ)) ^ k) ≤ (((7 : ℚ) / 6) : ℚ) := by
        have h := w20_f_le (show Nat.Prime 7 by norm_num) (D.factorization 7)
        norm_num at h
        exact h
      have hIEnn : (0 : ℚ) ≤ I (w8Cofactor D 7) := by
        unfold I
        positivity
      have htE : (((110592 : ℚ) / 66521) : ℚ) ≤ I (w8Cofactor D 7) := by
        have hle : (((18432 : ℚ) / 9503) : ℚ) ≤ (((7 : ℚ) / 6) : ℚ) * I (w8Cofactor D 7) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((110592 : ℚ) / 66521) : ℚ) = (((18432 : ℚ) / 9503) : ℚ) / (((7 : ℚ) / 6) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((7 : ℚ) / 6) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 7) (N := M * 43) (D := D) (E := w8Cofactor D 7)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 7) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 7).primeFactors, ∀ e ∈ (w8Cofactor D 7).divisors, e < 7 →
          e.factorization p ≤ w20Kappa 7 ({3, 43} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 7 ({3, 43} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 7).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 7 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 7 ({3, 43} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 7 ({3, 43} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 7 ({3, 43} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 43 ≤ w20Kappa 7 ({3, 43} : Finset ℕ) 43
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 43 ≤ (w8Cofactor D 7).factorization 43 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 43
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (43 : ℕ) ≠ 7 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => e < 7), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13, 17, 43} : Finset ℕ) (w20Kappa 7 ({3, 43} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 7) (c := 7) (C := ({3, 43} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((110592 : ℚ) / 66521) : ℚ) - w20Fprod ({3, 11, 13, 17, 43} : Finset ℕ) (w20Kappa 7 ({3, 43} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => 7 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 7
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((18432 : ℚ) / 9503) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0032
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (7 : ℚ) * (D : ℚ) * ((((110592 : ℚ) / 66521) : ℚ) - w20Fprod ({3, 11, 13, 17, 43} : Finset ℕ) (w20Kappa 7 ({3, 43} : Finset ℕ))) ≤
            (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (7 : ℚ) * (D : ℚ) * ((((110592 : ℚ) / 66521) : ℚ) - w20Fprod ({3, 11, 13, 17, 43} : Finset ℕ) (w20Kappa 7 ({3, 43} : Finset ℕ))) ≤
              (7 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => 7 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((7 : ℚ) * ((((110592 : ℚ) / 66521) : ℚ) - w20Fprod ({3, 11, 13, 17, 43} : Finset ℕ) (w20Kappa 7 ({3, 43} : Finset ℕ)))) =
            (7 : ℚ) * (D : ℚ) * ((((110592 : ℚ) / 66521) : ℚ) - w20Fprod ({3, 11, 13, 17, 43} : Finset ℕ) (w20Kappa 7 ({3, 43} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((18432 : ℝ) / 9503) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((18432 : ℚ) / 9503) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((18432 : ℝ) / 9503))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((18432 : ℝ) / 9503)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((18432 : ℝ) / 9503)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((18432 : ℚ) / 9503) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hEdef : (w8Cofactor D 11) * 11 ^ D.factorization 11 = D :=
        Nat.div_mul_cancel (Nat.ordProj_dvd D 11)
      have hE0 : w8Cofactor D 11 ≠ 0 := by
        intro h0
        rw [h0] at hEdef
        simp at hEdef
        exact hDne hEdef.symm
      have hsuppE2 : (w8Cofactor D 11).primeFactors = (insert 43 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 11 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 11).primeFactors = ({3, 7, 13, 17, 43} : Finset ℕ) := by
        rw [hsuppE2]
        decide
      have hDEeq : D = 11 ^ D.factorization 11 * (w8Cofactor D 11) := by
        rw [mul_comm]
        exact (Nat.div_mul_cancel (Nat.ordProj_dvd D 11)).symm
      have hpE : ¬ 11 ∣ (w8Cofactor D 11) := by
        have h0 := w20_exp_cofactor_self (show Nat.Prime 11 by norm_num) hDne
        intro hdvd
        have hpos := (show Nat.Prime 11 by norm_num).factorization_pos_of_dvd hE0 hdvd
        omega
      have hexpMq : ∀ r : ℕ, (M * 43).factorization r = M.factorization r + (if 43 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (43 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 43 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (11 ^ (D.factorization 11 + 1) * (w8Cofactor D 11)).factorization r ≤
          (M * 43).factorization r := by
        intro r
        have hexp1 : ((11 ^ (D.factorization 11 + 1)) * (w8Cofactor D 11)).factorization r =
            (11 ^ (D.factorization 11 + 1)).factorization r + (w8Cofactor D 11).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (11 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 11
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 11, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (43 : ℕ) = 11 by norm_num), add_zero]
          have hDeq2 := hexpD 11 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 43 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 11 + 1), (1 / (11 : ℚ)) ^ k) *
          I (w8Cofactor D 11) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 11 ∈ insert 43 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
        congr 1
        apply Finset.prod_congr rfl
        intro r hr
        rw [Finset.mem_erase] at hr
        rw [w20_exp_cofactor_ne (by norm_num) hDne hr.1]
      have hfbound : (∑ k ∈ Finset.range (D.factorization 11 + 1), (1 / (11 : ℚ)) ^ k) ≤ (((11 : ℚ) / 10) : ℚ) := by
        have h := w20_f_le (show Nat.Prime 11 by norm_num) (D.factorization 11)
        norm_num at h
        exact h
      have hIEnn : (0 : ℚ) ≤ I (w8Cofactor D 11) := by
        unfold I
        positivity
      have htE : (((184320 : ℚ) / 104533) : ℚ) ≤ I (w8Cofactor D 11) := by
        have hle : (((18432 : ℚ) / 9503) : ℚ) ≤ (((11 : ℚ) / 10) : ℚ) * I (w8Cofactor D 11) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((184320 : ℚ) / 104533) : ℚ) = (((18432 : ℚ) / 9503) : ℚ) / (((11 : ℚ) / 10) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((11 : ℚ) / 10) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 11) (N := M * 43) (D := D) (E := w8Cofactor D 11)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 11) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 11).primeFactors, ∀ e ∈ (w8Cofactor D 11).divisors, e < 11 →
          e.factorization p ≤ w20Kappa 11 ({3, 43} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 11 ({3, 43} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 11).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 11 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 7 ≤ w20Kappa 11 ({3, 43} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 11 ({3, 43} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 11 ({3, 43} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 43 ≤ w20Kappa 11 ({3, 43} : Finset ℕ) 43
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 43 ≤ (w8Cofactor D 11).factorization 43 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 43
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (43 : ℕ) ≠ 11 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => e < 11), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13, 17, 43} : Finset ℕ) (w20Kappa 11 ({3, 43} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 11) (c := 11) (C := ({3, 43} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((184320 : ℚ) / 104533) : ℚ) - w20Fprod ({3, 7, 13, 17, 43} : Finset ℕ) (w20Kappa 11 ({3, 43} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => 11 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 11
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((18432 : ℚ) / 9503) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0033
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (11 : ℚ) * (D : ℚ) * ((((184320 : ℚ) / 104533) : ℚ) - w20Fprod ({3, 7, 13, 17, 43} : Finset ℕ) (w20Kappa 11 ({3, 43} : Finset ℕ))) ≤
            (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (11 : ℚ) * (D : ℚ) * ((((184320 : ℚ) / 104533) : ℚ) - w20Fprod ({3, 7, 13, 17, 43} : Finset ℕ) (w20Kappa 11 ({3, 43} : Finset ℕ))) ≤
              (11 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => 11 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((11 : ℚ) * ((((184320 : ℚ) / 104533) : ℚ) - w20Fprod ({3, 7, 13, 17, 43} : Finset ℕ) (w20Kappa 11 ({3, 43} : Finset ℕ)))) =
            (11 : ℚ) * (D : ℚ) * ((((184320 : ℚ) / 104533) : ℚ) - w20Fprod ({3, 7, 13, 17, 43} : Finset ℕ) (w20Kappa 11 ({3, 43} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((18432 : ℝ) / 9503) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((18432 : ℚ) / 9503) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((18432 : ℝ) / 9503))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((18432 : ℝ) / 9503)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((18432 : ℝ) / 9503)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((18432 : ℚ) / 9503) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hEdef : (w8Cofactor D 13) * 13 ^ D.factorization 13 = D :=
        Nat.div_mul_cancel (Nat.ordProj_dvd D 13)
      have hE0 : w8Cofactor D 13 ≠ 0 := by
        intro h0
        rw [h0] at hEdef
        simp at hEdef
        exact hDne hEdef.symm
      have hsuppE2 : (w8Cofactor D 13).primeFactors = (insert 43 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 13 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 13).primeFactors = ({3, 7, 11, 17, 43} : Finset ℕ) := by
        rw [hsuppE2]
        decide
      have hDEeq : D = 13 ^ D.factorization 13 * (w8Cofactor D 13) := by
        rw [mul_comm]
        exact (Nat.div_mul_cancel (Nat.ordProj_dvd D 13)).symm
      have hpE : ¬ 13 ∣ (w8Cofactor D 13) := by
        have h0 := w20_exp_cofactor_self (show Nat.Prime 13 by norm_num) hDne
        intro hdvd
        have hpos := (show Nat.Prime 13 by norm_num).factorization_pos_of_dvd hE0 hdvd
        omega
      have hexpMq : ∀ r : ℕ, (M * 43).factorization r = M.factorization r + (if 43 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (43 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 43 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (13 ^ (D.factorization 13 + 1) * (w8Cofactor D 13)).factorization r ≤
          (M * 43).factorization r := by
        intro r
        have hexp1 : ((13 ^ (D.factorization 13 + 1)) * (w8Cofactor D 13)).factorization r =
            (13 ^ (D.factorization 13 + 1)).factorization r + (w8Cofactor D 13).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (13 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 13
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 13, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (43 : ℕ) = 13 by norm_num), add_zero]
          have hDeq2 := hexpD 13 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 43 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 13 + 1), (1 / (13 : ℚ)) ^ k) *
          I (w8Cofactor D 13) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 13 ∈ insert 43 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
        congr 1
        apply Finset.prod_congr rfl
        intro r hr
        rw [Finset.mem_erase] at hr
        rw [w20_exp_cofactor_ne (by norm_num) hDne hr.1]
      have hfbound : (∑ k ∈ Finset.range (D.factorization 13 + 1), (1 / (13 : ℚ)) ^ k) ≤ (((13 : ℚ) / 12) : ℚ) := by
        have h := w20_f_le (show Nat.Prime 13 by norm_num) (D.factorization 13)
        norm_num at h
        exact h
      have hIEnn : (0 : ℚ) ≤ I (w8Cofactor D 13) := by
        unfold I
        positivity
      have htE : (((221184 : ℚ) / 123539) : ℚ) ≤ I (w8Cofactor D 13) := by
        have hle : (((18432 : ℚ) / 9503) : ℚ) ≤ (((13 : ℚ) / 12) : ℚ) * I (w8Cofactor D 13) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((221184 : ℚ) / 123539) : ℚ) = (((18432 : ℚ) / 9503) : ℚ) / (((13 : ℚ) / 12) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((13 : ℚ) / 12) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 13) (N := M * 43) (D := D) (E := w8Cofactor D 13)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 13) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 13).primeFactors, ∀ e ∈ (w8Cofactor D 13).divisors, e < 13 →
          e.factorization p ≤ w20Kappa 13 ({3, 43} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 13 ({3, 43} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 13).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 13 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 7 ≤ w20Kappa 13 ({3, 43} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 13 ({3, 43} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 13 ({3, 43} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 43 ≤ w20Kappa 13 ({3, 43} : Finset ℕ) 43
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 43 ≤ (w8Cofactor D 13).factorization 43 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 43
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (43 : ℕ) ≠ 13 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => e < 13), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 11, 17, 43} : Finset ℕ) (w20Kappa 13 ({3, 43} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 13) (c := 13) (C := ({3, 43} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((221184 : ℚ) / 123539) : ℚ) - w20Fprod ({3, 7, 11, 17, 43} : Finset ℕ) (w20Kappa 13 ({3, 43} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => 13 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 13
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((18432 : ℚ) / 9503) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0034
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (13 : ℚ) * (D : ℚ) * ((((221184 : ℚ) / 123539) : ℚ) - w20Fprod ({3, 7, 11, 17, 43} : Finset ℕ) (w20Kappa 13 ({3, 43} : Finset ℕ))) ≤
            (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (13 : ℚ) * (D : ℚ) * ((((221184 : ℚ) / 123539) : ℚ) - w20Fprod ({3, 7, 11, 17, 43} : Finset ℕ) (w20Kappa 13 ({3, 43} : Finset ℕ))) ≤
              (13 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => 13 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((13 : ℚ) * ((((221184 : ℚ) / 123539) : ℚ) - w20Fprod ({3, 7, 11, 17, 43} : Finset ℕ) (w20Kappa 13 ({3, 43} : Finset ℕ)))) =
            (13 : ℚ) * (D : ℚ) * ((((221184 : ℚ) / 123539) : ℚ) - w20Fprod ({3, 7, 11, 17, 43} : Finset ℕ) (w20Kappa 13 ({3, 43} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((18432 : ℝ) / 9503) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((18432 : ℚ) / 9503) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((18432 : ℝ) / 9503))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((18432 : ℝ) / 9503)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((18432 : ℝ) / 9503)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((18432 : ℚ) / 9503) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hEdef : (w8Cofactor D 17) * 17 ^ D.factorization 17 = D :=
        Nat.div_mul_cancel (Nat.ordProj_dvd D 17)
      have hE0 : w8Cofactor D 17 ≠ 0 := by
        intro h0
        rw [h0] at hEdef
        simp at hEdef
        exact hDne hEdef.symm
      have hsuppE2 : (w8Cofactor D 17).primeFactors = (insert 43 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 17 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 17).primeFactors = ({3, 7, 11, 13, 43} : Finset ℕ) := by
        rw [hsuppE2]
        decide
      have hDEeq : D = 17 ^ D.factorization 17 * (w8Cofactor D 17) := by
        rw [mul_comm]
        exact (Nat.div_mul_cancel (Nat.ordProj_dvd D 17)).symm
      have hpE : ¬ 17 ∣ (w8Cofactor D 17) := by
        have h0 := w20_exp_cofactor_self (show Nat.Prime 17 by norm_num) hDne
        intro hdvd
        have hpos := (show Nat.Prime 17 by norm_num).factorization_pos_of_dvd hE0 hdvd
        omega
      have hexpMq : ∀ r : ℕ, (M * 43).factorization r = M.factorization r + (if 43 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (43 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 43 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (17 ^ (D.factorization 17 + 1) * (w8Cofactor D 17)).factorization r ≤
          (M * 43).factorization r := by
        intro r
        have hexp1 : ((17 ^ (D.factorization 17 + 1)) * (w8Cofactor D 17)).factorization r =
            (17 ^ (D.factorization 17 + 1)).factorization r + (w8Cofactor D 17).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (17 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 17
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 17, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (43 : ℕ) = 17 by norm_num), add_zero]
          have hDeq2 := hexpD 17 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 43 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 17 + 1), (1 / (17 : ℚ)) ^ k) *
          I (w8Cofactor D 17) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 17 ∈ insert 43 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
        congr 1
        apply Finset.prod_congr rfl
        intro r hr
        rw [Finset.mem_erase] at hr
        rw [w20_exp_cofactor_ne (by norm_num) hDne hr.1]
      have hfbound : (∑ k ∈ Finset.range (D.factorization 17 + 1), (1 / (17 : ℚ)) ^ k) ≤ (((17 : ℚ) / 16) : ℚ) := by
        have h := w20_f_le (show Nat.Prime 17 by norm_num) (D.factorization 17)
        norm_num at h
        exact h
      have hIEnn : (0 : ℚ) ≤ I (w8Cofactor D 17) := by
        unfold I
        positivity
      have htE : (((294912 : ℚ) / 161551) : ℚ) ≤ I (w8Cofactor D 17) := by
        have hle : (((18432 : ℚ) / 9503) : ℚ) ≤ (((17 : ℚ) / 16) : ℚ) * I (w8Cofactor D 17) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((294912 : ℚ) / 161551) : ℚ) = (((18432 : ℚ) / 9503) : ℚ) / (((17 : ℚ) / 16) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((17 : ℚ) / 16) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 17) (N := M * 43) (D := D) (E := w8Cofactor D 17)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 17) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 17).primeFactors, ∀ e ∈ (w8Cofactor D 17).divisors, e < 17 →
          e.factorization p ≤ w20Kappa 17 ({3, 43} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 17 ({3, 43} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 17).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 17 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 7 ≤ w20Kappa 17 ({3, 43} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 17 ({3, 43} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 17 ({3, 43} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 43 ≤ w20Kappa 17 ({3, 43} : Finset ℕ) 43
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 43 ≤ (w8Cofactor D 17).factorization 43 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 43
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (43 : ℕ) ≠ 17 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => e < 17), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 11, 13, 43} : Finset ℕ) (w20Kappa 17 ({3, 43} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 17) (c := 17) (C := ({3, 43} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((294912 : ℚ) / 161551) : ℚ) - w20Fprod ({3, 7, 11, 13, 43} : Finset ℕ) (w20Kappa 17 ({3, 43} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => 17 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 17
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((18432 : ℚ) / 9503) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0035
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (17 : ℚ) * (D : ℚ) * ((((294912 : ℚ) / 161551) : ℚ) - w20Fprod ({3, 7, 11, 13, 43} : Finset ℕ) (w20Kappa 17 ({3, 43} : Finset ℕ))) ≤
            (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (17 : ℚ) * (D : ℚ) * ((((294912 : ℚ) / 161551) : ℚ) - w20Fprod ({3, 7, 11, 13, 43} : Finset ℕ) (w20Kappa 17 ({3, 43} : Finset ℕ))) ≤
              (17 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => 17 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((17 : ℚ) * ((((294912 : ℚ) / 161551) : ℚ) - w20Fprod ({3, 7, 11, 13, 43} : Finset ℕ) (w20Kappa 17 ({3, 43} : Finset ℕ)))) =
            (17 : ℚ) * (D : ℚ) * ((((294912 : ℚ) / 161551) : ℚ) - w20Fprod ({3, 7, 11, 13, 43} : Finset ℕ) (w20Kappa 17 ({3, 43} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((18432 : ℝ) / 9503) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((18432 : ℚ) / 9503) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((18432 : ℝ) / 9503))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((18432 : ℝ) / 9503)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((18432 : ℝ) / 9503)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((18432 : ℚ) / 9503) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]




open Finset

set_option maxHeartbeats 6400000 in
theorem w20gapA_qd_PV_b1_q47 {M q D D' : ℕ} (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDmem : D ∈ (M * q).properDivisors) (hgt : 100000000 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({3, 7, 11, 13, 17} : Finset ℕ)) (hqmem : q ∈ w12QsA)
    (hb3 : D.factorization 3 ≤ 1) (hqeq : q = 47) :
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
  have hb3eqD : D.factorization 3 = 1 := by omega
  · have htD : (((221184 : ℚ) / 114257) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 47 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 47
          exact le_of_eq hbq.symm
        · show (1 : ℕ) ≤ D.factorization 3
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hf3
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
      have heval : (∏ p ∈ insert 47 ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 47 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((221184 : ℚ) / 114257) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
    rcases hpPV with rfl | rfl | rfl | rfl | rfl
    · have hEdef : (w8Cofactor D 3) * 3 ^ D.factorization 3 = D :=
        Nat.div_mul_cancel (Nat.ordProj_dvd D 3)
      have hE0 : w8Cofactor D 3 ≠ 0 := by
        intro h0
        rw [h0] at hEdef
        simp at hEdef
        exact hDne hEdef.symm
      have hsuppE2 : (w8Cofactor D 3).primeFactors = (insert 47 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 3 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 3).primeFactors = ({7, 11, 13, 17, 47} : Finset ℕ) := by
        rw [hsuppE2]
        decide
      have hDEeq : D = 3 ^ D.factorization 3 * (w8Cofactor D 3) := by
        rw [mul_comm]
        exact (Nat.div_mul_cancel (Nat.ordProj_dvd D 3)).symm
      have hpE : ¬ 3 ∣ (w8Cofactor D 3) := by
        have h0 := w20_exp_cofactor_self (show Nat.Prime 3 by norm_num) hDne
        intro hdvd
        have hpos := (show Nat.Prime 3 by norm_num).factorization_pos_of_dvd hE0 hdvd
        omega
      have hexpMq : ∀ r : ℕ, (M * 47).factorization r = M.factorization r + (if 47 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (47 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 47 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (3 ^ (D.factorization 3 + 1) * (w8Cofactor D 3)).factorization r ≤
          (M * 47).factorization r := by
        intro r
        have hexp1 : ((3 ^ (D.factorization 3 + 1)) * (w8Cofactor D 3)).factorization r =
            (3 ^ (D.factorization 3 + 1)).factorization r + (w8Cofactor D 3).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (3 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 3
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 3, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (47 : ℕ) = 3 by norm_num), add_zero]
          have hDeq2 := hexpD 3 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 47 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 3 + 1), (1 / (3 : ℚ)) ^ k) *
          I (w8Cofactor D 3) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 3 ∈ insert 47 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
        congr 1
        apply Finset.prod_congr rfl
        intro r hr
        rw [Finset.mem_erase] at hr
        rw [w20_exp_cofactor_ne (by norm_num) hDne hr.1]
      have hfbound : (∑ k ∈ Finset.range (D.factorization 3 + 1), (1 / (3 : ℚ)) ^ k) ≤ (((4 : ℚ) / 3) : ℚ) := by
        rw [hb3eqD]
        norm_num [Finset.sum_range_succ]
      have hIEnn : (0 : ℚ) ≤ I (w8Cofactor D 3) := by
        unfold I
        positivity
      have htE : (((165888 : ℚ) / 114257) : ℚ) ≤ I (w8Cofactor D 3) := by
        have hle : (((221184 : ℚ) / 114257) : ℚ) ≤ (((4 : ℚ) / 3) : ℚ) * I (w8Cofactor D 3) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((165888 : ℚ) / 114257) : ℚ) = (((221184 : ℚ) / 114257) : ℚ) / (((4 : ℚ) / 3) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((4 : ℚ) / 3) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 3) (N := M * 47) (D := D) (E := w8Cofactor D 3)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 3) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 3).primeFactors, ∀ e ∈ (w8Cofactor D 3).divisors, e < 3 →
          e.factorization p ≤ w20Kappa 3 ({47} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 ({47} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 3 ({47} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 3 ({47} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 3 ({47} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 47 ≤ w20Kappa 3 ({47} : Finset ℕ) 47
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 47 ≤ (w8Cofactor D 3).factorization 47 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 47
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (47 : ℕ) ≠ 3 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => e < 3), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 11, 13, 17, 47} : Finset ℕ) (w20Kappa 3 ({47} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 3) (c := 3) (C := ({47} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((165888 : ℚ) / 114257) : ℚ) - w20Fprod ({7, 11, 13, 17, 47} : Finset ℕ) (w20Kappa 3 ({47} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => 3 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 3
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((221184 : ℚ) / 114257) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0036
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (3 : ℚ) * (D : ℚ) * ((((165888 : ℚ) / 114257) : ℚ) - w20Fprod ({7, 11, 13, 17, 47} : Finset ℕ) (w20Kappa 3 ({47} : Finset ℕ))) ≤
            (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (3 : ℚ) * (D : ℚ) * ((((165888 : ℚ) / 114257) : ℚ) - w20Fprod ({7, 11, 13, 17, 47} : Finset ℕ) (w20Kappa 3 ({47} : Finset ℕ))) ≤
              (3 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => 3 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((3 : ℚ) * ((((165888 : ℚ) / 114257) : ℚ) - w20Fprod ({7, 11, 13, 17, 47} : Finset ℕ) (w20Kappa 3 ({47} : Finset ℕ)))) =
            (3 : ℚ) * (D : ℚ) * ((((165888 : ℚ) / 114257) : ℚ) - w20Fprod ({7, 11, 13, 17, 47} : Finset ℕ) (w20Kappa 3 ({47} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((221184 : ℝ) / 114257) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((221184 : ℚ) / 114257) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((221184 : ℝ) / 114257))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((221184 : ℝ) / 114257)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((221184 : ℝ) / 114257)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((221184 : ℚ) / 114257) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hEdef : (w8Cofactor D 7) * 7 ^ D.factorization 7 = D :=
        Nat.div_mul_cancel (Nat.ordProj_dvd D 7)
      have hE0 : w8Cofactor D 7 ≠ 0 := by
        intro h0
        rw [h0] at hEdef
        simp at hEdef
        exact hDne hEdef.symm
      have hsuppE2 : (w8Cofactor D 7).primeFactors = (insert 47 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 7 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 7).primeFactors = ({3, 11, 13, 17, 47} : Finset ℕ) := by
        rw [hsuppE2]
        decide
      have hDEeq : D = 7 ^ D.factorization 7 * (w8Cofactor D 7) := by
        rw [mul_comm]
        exact (Nat.div_mul_cancel (Nat.ordProj_dvd D 7)).symm
      have hpE : ¬ 7 ∣ (w8Cofactor D 7) := by
        have h0 := w20_exp_cofactor_self (show Nat.Prime 7 by norm_num) hDne
        intro hdvd
        have hpos := (show Nat.Prime 7 by norm_num).factorization_pos_of_dvd hE0 hdvd
        omega
      have hexpMq : ∀ r : ℕ, (M * 47).factorization r = M.factorization r + (if 47 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (47 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 47 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (7 ^ (D.factorization 7 + 1) * (w8Cofactor D 7)).factorization r ≤
          (M * 47).factorization r := by
        intro r
        have hexp1 : ((7 ^ (D.factorization 7 + 1)) * (w8Cofactor D 7)).factorization r =
            (7 ^ (D.factorization 7 + 1)).factorization r + (w8Cofactor D 7).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (7 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 7
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 7, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (47 : ℕ) = 7 by norm_num), add_zero]
          have hDeq2 := hexpD 7 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 47 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 7 + 1), (1 / (7 : ℚ)) ^ k) *
          I (w8Cofactor D 7) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 7 ∈ insert 47 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
        congr 1
        apply Finset.prod_congr rfl
        intro r hr
        rw [Finset.mem_erase] at hr
        rw [w20_exp_cofactor_ne (by norm_num) hDne hr.1]
      have hfbound : (∑ k ∈ Finset.range (D.factorization 7 + 1), (1 / (7 : ℚ)) ^ k) ≤ (((7 : ℚ) / 6) : ℚ) := by
        have h := w20_f_le (show Nat.Prime 7 by norm_num) (D.factorization 7)
        norm_num at h
        exact h
      have hIEnn : (0 : ℚ) ≤ I (w8Cofactor D 7) := by
        unfold I
        positivity
      have htE : (((1327104 : ℚ) / 799799) : ℚ) ≤ I (w8Cofactor D 7) := by
        have hle : (((221184 : ℚ) / 114257) : ℚ) ≤ (((7 : ℚ) / 6) : ℚ) * I (w8Cofactor D 7) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((1327104 : ℚ) / 799799) : ℚ) = (((221184 : ℚ) / 114257) : ℚ) / (((7 : ℚ) / 6) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((7 : ℚ) / 6) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 7) (N := M * 47) (D := D) (E := w8Cofactor D 7)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 7) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 7).primeFactors, ∀ e ∈ (w8Cofactor D 7).divisors, e < 7 →
          e.factorization p ≤ w20Kappa 7 ({3, 47} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 7 ({3, 47} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 7).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 7 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 7 ({3, 47} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 7 ({3, 47} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 7 ({3, 47} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 47 ≤ w20Kappa 7 ({3, 47} : Finset ℕ) 47
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 47 ≤ (w8Cofactor D 7).factorization 47 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 47
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (47 : ℕ) ≠ 7 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => e < 7), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13, 17, 47} : Finset ℕ) (w20Kappa 7 ({3, 47} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 7) (c := 7) (C := ({3, 47} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((1327104 : ℚ) / 799799) : ℚ) - w20Fprod ({3, 11, 13, 17, 47} : Finset ℕ) (w20Kappa 7 ({3, 47} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => 7 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 7
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((221184 : ℚ) / 114257) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0037
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (7 : ℚ) * (D : ℚ) * ((((1327104 : ℚ) / 799799) : ℚ) - w20Fprod ({3, 11, 13, 17, 47} : Finset ℕ) (w20Kappa 7 ({3, 47} : Finset ℕ))) ≤
            (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (7 : ℚ) * (D : ℚ) * ((((1327104 : ℚ) / 799799) : ℚ) - w20Fprod ({3, 11, 13, 17, 47} : Finset ℕ) (w20Kappa 7 ({3, 47} : Finset ℕ))) ≤
              (7 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => 7 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((7 : ℚ) * ((((1327104 : ℚ) / 799799) : ℚ) - w20Fprod ({3, 11, 13, 17, 47} : Finset ℕ) (w20Kappa 7 ({3, 47} : Finset ℕ)))) =
            (7 : ℚ) * (D : ℚ) * ((((1327104 : ℚ) / 799799) : ℚ) - w20Fprod ({3, 11, 13, 17, 47} : Finset ℕ) (w20Kappa 7 ({3, 47} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((221184 : ℝ) / 114257) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((221184 : ℚ) / 114257) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((221184 : ℝ) / 114257))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((221184 : ℝ) / 114257)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((221184 : ℝ) / 114257)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((221184 : ℚ) / 114257) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hEdef : (w8Cofactor D 11) * 11 ^ D.factorization 11 = D :=
        Nat.div_mul_cancel (Nat.ordProj_dvd D 11)
      have hE0 : w8Cofactor D 11 ≠ 0 := by
        intro h0
        rw [h0] at hEdef
        simp at hEdef
        exact hDne hEdef.symm
      have hsuppE2 : (w8Cofactor D 11).primeFactors = (insert 47 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 11 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 11).primeFactors = ({3, 7, 13, 17, 47} : Finset ℕ) := by
        rw [hsuppE2]
        decide
      have hDEeq : D = 11 ^ D.factorization 11 * (w8Cofactor D 11) := by
        rw [mul_comm]
        exact (Nat.div_mul_cancel (Nat.ordProj_dvd D 11)).symm
      have hpE : ¬ 11 ∣ (w8Cofactor D 11) := by
        have h0 := w20_exp_cofactor_self (show Nat.Prime 11 by norm_num) hDne
        intro hdvd
        have hpos := (show Nat.Prime 11 by norm_num).factorization_pos_of_dvd hE0 hdvd
        omega
      have hexpMq : ∀ r : ℕ, (M * 47).factorization r = M.factorization r + (if 47 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (47 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 47 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (11 ^ (D.factorization 11 + 1) * (w8Cofactor D 11)).factorization r ≤
          (M * 47).factorization r := by
        intro r
        have hexp1 : ((11 ^ (D.factorization 11 + 1)) * (w8Cofactor D 11)).factorization r =
            (11 ^ (D.factorization 11 + 1)).factorization r + (w8Cofactor D 11).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (11 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 11
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 11, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (47 : ℕ) = 11 by norm_num), add_zero]
          have hDeq2 := hexpD 11 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 47 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 11 + 1), (1 / (11 : ℚ)) ^ k) *
          I (w8Cofactor D 11) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 11 ∈ insert 47 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
        congr 1
        apply Finset.prod_congr rfl
        intro r hr
        rw [Finset.mem_erase] at hr
        rw [w20_exp_cofactor_ne (by norm_num) hDne hr.1]
      have hfbound : (∑ k ∈ Finset.range (D.factorization 11 + 1), (1 / (11 : ℚ)) ^ k) ≤ (((11 : ℚ) / 10) : ℚ) := by
        have h := w20_f_le (show Nat.Prime 11 by norm_num) (D.factorization 11)
        norm_num at h
        exact h
      have hIEnn : (0 : ℚ) ≤ I (w8Cofactor D 11) := by
        unfold I
        positivity
      have htE : (((2211840 : ℚ) / 1256827) : ℚ) ≤ I (w8Cofactor D 11) := by
        have hle : (((221184 : ℚ) / 114257) : ℚ) ≤ (((11 : ℚ) / 10) : ℚ) * I (w8Cofactor D 11) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((2211840 : ℚ) / 1256827) : ℚ) = (((221184 : ℚ) / 114257) : ℚ) / (((11 : ℚ) / 10) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((11 : ℚ) / 10) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 11) (N := M * 47) (D := D) (E := w8Cofactor D 11)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 11) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 11).primeFactors, ∀ e ∈ (w8Cofactor D 11).divisors, e < 11 →
          e.factorization p ≤ w20Kappa 11 ({3, 47} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 11 ({3, 47} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 11).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 11 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 7 ≤ w20Kappa 11 ({3, 47} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 11 ({3, 47} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 11 ({3, 47} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 47 ≤ w20Kappa 11 ({3, 47} : Finset ℕ) 47
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 47 ≤ (w8Cofactor D 11).factorization 47 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 47
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (47 : ℕ) ≠ 11 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => e < 11), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13, 17, 47} : Finset ℕ) (w20Kappa 11 ({3, 47} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 11) (c := 11) (C := ({3, 47} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((2211840 : ℚ) / 1256827) : ℚ) - w20Fprod ({3, 7, 13, 17, 47} : Finset ℕ) (w20Kappa 11 ({3, 47} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => 11 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 11
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((221184 : ℚ) / 114257) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0038
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (11 : ℚ) * (D : ℚ) * ((((2211840 : ℚ) / 1256827) : ℚ) - w20Fprod ({3, 7, 13, 17, 47} : Finset ℕ) (w20Kappa 11 ({3, 47} : Finset ℕ))) ≤
            (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (11 : ℚ) * (D : ℚ) * ((((2211840 : ℚ) / 1256827) : ℚ) - w20Fprod ({3, 7, 13, 17, 47} : Finset ℕ) (w20Kappa 11 ({3, 47} : Finset ℕ))) ≤
              (11 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => 11 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((11 : ℚ) * ((((2211840 : ℚ) / 1256827) : ℚ) - w20Fprod ({3, 7, 13, 17, 47} : Finset ℕ) (w20Kappa 11 ({3, 47} : Finset ℕ)))) =
            (11 : ℚ) * (D : ℚ) * ((((2211840 : ℚ) / 1256827) : ℚ) - w20Fprod ({3, 7, 13, 17, 47} : Finset ℕ) (w20Kappa 11 ({3, 47} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((221184 : ℝ) / 114257) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((221184 : ℚ) / 114257) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((221184 : ℝ) / 114257))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((221184 : ℝ) / 114257)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((221184 : ℝ) / 114257)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((221184 : ℚ) / 114257) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hEdef : (w8Cofactor D 13) * 13 ^ D.factorization 13 = D :=
        Nat.div_mul_cancel (Nat.ordProj_dvd D 13)
      have hE0 : w8Cofactor D 13 ≠ 0 := by
        intro h0
        rw [h0] at hEdef
        simp at hEdef
        exact hDne hEdef.symm
      have hsuppE2 : (w8Cofactor D 13).primeFactors = (insert 47 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 13 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 13).primeFactors = ({3, 7, 11, 17, 47} : Finset ℕ) := by
        rw [hsuppE2]
        decide
      have hDEeq : D = 13 ^ D.factorization 13 * (w8Cofactor D 13) := by
        rw [mul_comm]
        exact (Nat.div_mul_cancel (Nat.ordProj_dvd D 13)).symm
      have hpE : ¬ 13 ∣ (w8Cofactor D 13) := by
        have h0 := w20_exp_cofactor_self (show Nat.Prime 13 by norm_num) hDne
        intro hdvd
        have hpos := (show Nat.Prime 13 by norm_num).factorization_pos_of_dvd hE0 hdvd
        omega
      have hexpMq : ∀ r : ℕ, (M * 47).factorization r = M.factorization r + (if 47 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (47 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 47 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (13 ^ (D.factorization 13 + 1) * (w8Cofactor D 13)).factorization r ≤
          (M * 47).factorization r := by
        intro r
        have hexp1 : ((13 ^ (D.factorization 13 + 1)) * (w8Cofactor D 13)).factorization r =
            (13 ^ (D.factorization 13 + 1)).factorization r + (w8Cofactor D 13).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (13 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 13
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 13, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (47 : ℕ) = 13 by norm_num), add_zero]
          have hDeq2 := hexpD 13 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 47 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 13 + 1), (1 / (13 : ℚ)) ^ k) *
          I (w8Cofactor D 13) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 13 ∈ insert 47 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
        congr 1
        apply Finset.prod_congr rfl
        intro r hr
        rw [Finset.mem_erase] at hr
        rw [w20_exp_cofactor_ne (by norm_num) hDne hr.1]
      have hfbound : (∑ k ∈ Finset.range (D.factorization 13 + 1), (1 / (13 : ℚ)) ^ k) ≤ (((13 : ℚ) / 12) : ℚ) := by
        have h := w20_f_le (show Nat.Prime 13 by norm_num) (D.factorization 13)
        norm_num at h
        exact h
      have hIEnn : (0 : ℚ) ≤ I (w8Cofactor D 13) := by
        unfold I
        positivity
      have htE : (((2654208 : ℚ) / 1485341) : ℚ) ≤ I (w8Cofactor D 13) := by
        have hle : (((221184 : ℚ) / 114257) : ℚ) ≤ (((13 : ℚ) / 12) : ℚ) * I (w8Cofactor D 13) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((2654208 : ℚ) / 1485341) : ℚ) = (((221184 : ℚ) / 114257) : ℚ) / (((13 : ℚ) / 12) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((13 : ℚ) / 12) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 13) (N := M * 47) (D := D) (E := w8Cofactor D 13)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 13) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 13).primeFactors, ∀ e ∈ (w8Cofactor D 13).divisors, e < 13 →
          e.factorization p ≤ w20Kappa 13 ({3, 47} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 13 ({3, 47} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 13).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 13 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 7 ≤ w20Kappa 13 ({3, 47} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 13 ({3, 47} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 13 ({3, 47} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 47 ≤ w20Kappa 13 ({3, 47} : Finset ℕ) 47
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 47 ≤ (w8Cofactor D 13).factorization 47 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 47
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (47 : ℕ) ≠ 13 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => e < 13), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 11, 17, 47} : Finset ℕ) (w20Kappa 13 ({3, 47} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 13) (c := 13) (C := ({3, 47} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((2654208 : ℚ) / 1485341) : ℚ) - w20Fprod ({3, 7, 11, 17, 47} : Finset ℕ) (w20Kappa 13 ({3, 47} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => 13 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 13
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((221184 : ℚ) / 114257) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0039
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (13 : ℚ) * (D : ℚ) * ((((2654208 : ℚ) / 1485341) : ℚ) - w20Fprod ({3, 7, 11, 17, 47} : Finset ℕ) (w20Kappa 13 ({3, 47} : Finset ℕ))) ≤
            (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (13 : ℚ) * (D : ℚ) * ((((2654208 : ℚ) / 1485341) : ℚ) - w20Fprod ({3, 7, 11, 17, 47} : Finset ℕ) (w20Kappa 13 ({3, 47} : Finset ℕ))) ≤
              (13 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => 13 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((13 : ℚ) * ((((2654208 : ℚ) / 1485341) : ℚ) - w20Fprod ({3, 7, 11, 17, 47} : Finset ℕ) (w20Kappa 13 ({3, 47} : Finset ℕ)))) =
            (13 : ℚ) * (D : ℚ) * ((((2654208 : ℚ) / 1485341) : ℚ) - w20Fprod ({3, 7, 11, 17, 47} : Finset ℕ) (w20Kappa 13 ({3, 47} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((221184 : ℝ) / 114257) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((221184 : ℚ) / 114257) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((221184 : ℝ) / 114257))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((221184 : ℝ) / 114257)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((221184 : ℝ) / 114257)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((221184 : ℚ) / 114257) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hEdef : (w8Cofactor D 17) * 17 ^ D.factorization 17 = D :=
        Nat.div_mul_cancel (Nat.ordProj_dvd D 17)
      have hE0 : w8Cofactor D 17 ≠ 0 := by
        intro h0
        rw [h0] at hEdef
        simp at hEdef
        exact hDne hEdef.symm
      have hsuppE2 : (w8Cofactor D 17).primeFactors = (insert 47 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 17 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 17).primeFactors = ({3, 7, 11, 13, 47} : Finset ℕ) := by
        rw [hsuppE2]
        decide
      have hDEeq : D = 17 ^ D.factorization 17 * (w8Cofactor D 17) := by
        rw [mul_comm]
        exact (Nat.div_mul_cancel (Nat.ordProj_dvd D 17)).symm
      have hpE : ¬ 17 ∣ (w8Cofactor D 17) := by
        have h0 := w20_exp_cofactor_self (show Nat.Prime 17 by norm_num) hDne
        intro hdvd
        have hpos := (show Nat.Prime 17 by norm_num).factorization_pos_of_dvd hE0 hdvd
        omega
      have hexpMq : ∀ r : ℕ, (M * 47).factorization r = M.factorization r + (if 47 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (47 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 47 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (17 ^ (D.factorization 17 + 1) * (w8Cofactor D 17)).factorization r ≤
          (M * 47).factorization r := by
        intro r
        have hexp1 : ((17 ^ (D.factorization 17 + 1)) * (w8Cofactor D 17)).factorization r =
            (17 ^ (D.factorization 17 + 1)).factorization r + (w8Cofactor D 17).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (17 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 17
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 17, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (47 : ℕ) = 17 by norm_num), add_zero]
          have hDeq2 := hexpD 17 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 47 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 17 + 1), (1 / (17 : ℚ)) ^ k) *
          I (w8Cofactor D 17) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 17 ∈ insert 47 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
        congr 1
        apply Finset.prod_congr rfl
        intro r hr
        rw [Finset.mem_erase] at hr
        rw [w20_exp_cofactor_ne (by norm_num) hDne hr.1]
      have hfbound : (∑ k ∈ Finset.range (D.factorization 17 + 1), (1 / (17 : ℚ)) ^ k) ≤ (((17 : ℚ) / 16) : ℚ) := by
        have h := w20_f_le (show Nat.Prime 17 by norm_num) (D.factorization 17)
        norm_num at h
        exact h
      have hIEnn : (0 : ℚ) ≤ I (w8Cofactor D 17) := by
        unfold I
        positivity
      have htE : (((3538944 : ℚ) / 1942369) : ℚ) ≤ I (w8Cofactor D 17) := by
        have hle : (((221184 : ℚ) / 114257) : ℚ) ≤ (((17 : ℚ) / 16) : ℚ) * I (w8Cofactor D 17) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((3538944 : ℚ) / 1942369) : ℚ) = (((221184 : ℚ) / 114257) : ℚ) / (((17 : ℚ) / 16) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((17 : ℚ) / 16) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 17) (N := M * 47) (D := D) (E := w8Cofactor D 17)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 17) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 17).primeFactors, ∀ e ∈ (w8Cofactor D 17).divisors, e < 17 →
          e.factorization p ≤ w20Kappa 17 ({3, 47} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 17 ({3, 47} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 17).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 17 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 7 ≤ w20Kappa 17 ({3, 47} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 17 ({3, 47} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 17 ({3, 47} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 47 ≤ w20Kappa 17 ({3, 47} : Finset ℕ) 47
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 47 ≤ (w8Cofactor D 17).factorization 47 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 47
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (47 : ℕ) ≠ 17 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => e < 17), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 11, 13, 47} : Finset ℕ) (w20Kappa 17 ({3, 47} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 17) (c := 17) (C := ({3, 47} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((3538944 : ℚ) / 1942369) : ℚ) - w20Fprod ({3, 7, 11, 13, 47} : Finset ℕ) (w20Kappa 17 ({3, 47} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => 17 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 17
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((221184 : ℚ) / 114257) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0040
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (17 : ℚ) * (D : ℚ) * ((((3538944 : ℚ) / 1942369) : ℚ) - w20Fprod ({3, 7, 11, 13, 47} : Finset ℕ) (w20Kappa 17 ({3, 47} : Finset ℕ))) ≤
            (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (17 : ℚ) * (D : ℚ) * ((((3538944 : ℚ) / 1942369) : ℚ) - w20Fprod ({3, 7, 11, 13, 47} : Finset ℕ) (w20Kappa 17 ({3, 47} : Finset ℕ))) ≤
              (17 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => 17 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((17 : ℚ) * ((((3538944 : ℚ) / 1942369) : ℚ) - w20Fprod ({3, 7, 11, 13, 47} : Finset ℕ) (w20Kappa 17 ({3, 47} : Finset ℕ)))) =
            (17 : ℚ) * (D : ℚ) * ((((3538944 : ℚ) / 1942369) : ℚ) - w20Fprod ({3, 7, 11, 13, 47} : Finset ℕ) (w20Kappa 17 ({3, 47} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((221184 : ℝ) / 114257) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((221184 : ℚ) / 114257) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((221184 : ℝ) / 114257))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((221184 : ℝ) / 114257)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((221184 : ℝ) / 114257)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((221184 : ℚ) / 114257) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]




open Finset

set_option maxHeartbeats 6400000 in
theorem w20gapA_qd_PV_b1_q5 {M q D D' : ℕ} (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDmem : D ∈ (M * q).properDivisors) (hgt : 100000000 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({3, 7, 11, 13, 17} : Finset ℕ)) (hqmem : q ∈ w12QsA)
    (hb3 : D.factorization 3 ≤ 1) (hqeq : q = 5) :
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
  have hb3eqD : D.factorization 3 = 1 := by omega
  · have htD : (((27648 : ℚ) / 12155) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 5 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 5
          exact le_of_eq hbq.symm
        · show (1 : ℕ) ≤ D.factorization 3
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hf3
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
      have heval : (∏ p ∈ insert 5 ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 5 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((27648 : ℚ) / 12155) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
    rcases hpPV with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have h2 : (2 : ℚ) ≤ (((27648 : ℚ) / 12155) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((27648 : ℚ) / 12155) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((27648 : ℚ) / 12155) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((27648 : ℚ) / 12155) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((27648 : ℚ) / 12155) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]




open Finset

set_option maxHeartbeats 6400000 in
theorem w20gapA_qd_PV_b1_q53 {M q D D' : ℕ} (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDmem : D ∈ (M * q).properDivisors) (hgt : 100000000 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({3, 7, 11, 13, 17} : Finset ℕ)) (hqmem : q ∈ w12QsA)
    (hb3 : D.factorization 3 ≤ 1) (hqeq : q = 53) :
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
  have hb3eqD : D.factorization 3 = 1 := by omega
  · have htD : (((248832 : ℚ) / 128843) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 53 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 53
          exact le_of_eq hbq.symm
        · show (1 : ℕ) ≤ D.factorization 3
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hf3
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
      have heval : (∏ p ∈ insert 53 ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 53 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((248832 : ℚ) / 128843) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
    rcases hpPV with rfl | rfl | rfl | rfl | rfl
    · have hEdef : (w8Cofactor D 3) * 3 ^ D.factorization 3 = D :=
        Nat.div_mul_cancel (Nat.ordProj_dvd D 3)
      have hE0 : w8Cofactor D 3 ≠ 0 := by
        intro h0
        rw [h0] at hEdef
        simp at hEdef
        exact hDne hEdef.symm
      have hsuppE2 : (w8Cofactor D 3).primeFactors = (insert 53 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 3 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 3).primeFactors = ({7, 11, 13, 17, 53} : Finset ℕ) := by
        rw [hsuppE2]
        decide
      have hDEeq : D = 3 ^ D.factorization 3 * (w8Cofactor D 3) := by
        rw [mul_comm]
        exact (Nat.div_mul_cancel (Nat.ordProj_dvd D 3)).symm
      have hpE : ¬ 3 ∣ (w8Cofactor D 3) := by
        have h0 := w20_exp_cofactor_self (show Nat.Prime 3 by norm_num) hDne
        intro hdvd
        have hpos := (show Nat.Prime 3 by norm_num).factorization_pos_of_dvd hE0 hdvd
        omega
      have hexpMq : ∀ r : ℕ, (M * 53).factorization r = M.factorization r + (if 53 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (53 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 53 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (3 ^ (D.factorization 3 + 1) * (w8Cofactor D 3)).factorization r ≤
          (M * 53).factorization r := by
        intro r
        have hexp1 : ((3 ^ (D.factorization 3 + 1)) * (w8Cofactor D 3)).factorization r =
            (3 ^ (D.factorization 3 + 1)).factorization r + (w8Cofactor D 3).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (3 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 3
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 3, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (53 : ℕ) = 3 by norm_num), add_zero]
          have hDeq2 := hexpD 3 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 53 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 3 + 1), (1 / (3 : ℚ)) ^ k) *
          I (w8Cofactor D 3) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 3 ∈ insert 53 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
        congr 1
        apply Finset.prod_congr rfl
        intro r hr
        rw [Finset.mem_erase] at hr
        rw [w20_exp_cofactor_ne (by norm_num) hDne hr.1]
      have hfbound : (∑ k ∈ Finset.range (D.factorization 3 + 1), (1 / (3 : ℚ)) ^ k) ≤ (((4 : ℚ) / 3) : ℚ) := by
        rw [hb3eqD]
        norm_num [Finset.sum_range_succ]
      have hIEnn : (0 : ℚ) ≤ I (w8Cofactor D 3) := by
        unfold I
        positivity
      have htE : (((186624 : ℚ) / 128843) : ℚ) ≤ I (w8Cofactor D 3) := by
        have hle : (((248832 : ℚ) / 128843) : ℚ) ≤ (((4 : ℚ) / 3) : ℚ) * I (w8Cofactor D 3) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((186624 : ℚ) / 128843) : ℚ) = (((248832 : ℚ) / 128843) : ℚ) / (((4 : ℚ) / 3) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((4 : ℚ) / 3) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 3) (N := M * 53) (D := D) (E := w8Cofactor D 3)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 3) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 3).primeFactors, ∀ e ∈ (w8Cofactor D 3).divisors, e < 3 →
          e.factorization p ≤ w20Kappa 3 ({53} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 ({53} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 3 ({53} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 3 ({53} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 3 ({53} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 53 ≤ w20Kappa 3 ({53} : Finset ℕ) 53
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 53 ≤ (w8Cofactor D 3).factorization 53 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 53
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (53 : ℕ) ≠ 3 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => e < 3), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 11, 13, 17, 53} : Finset ℕ) (w20Kappa 3 ({53} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 3) (c := 3) (C := ({53} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((186624 : ℚ) / 128843) : ℚ) - w20Fprod ({7, 11, 13, 17, 53} : Finset ℕ) (w20Kappa 3 ({53} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => 3 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 3
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((248832 : ℚ) / 128843) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0041
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (3 : ℚ) * (D : ℚ) * ((((186624 : ℚ) / 128843) : ℚ) - w20Fprod ({7, 11, 13, 17, 53} : Finset ℕ) (w20Kappa 3 ({53} : Finset ℕ))) ≤
            (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (3 : ℚ) * (D : ℚ) * ((((186624 : ℚ) / 128843) : ℚ) - w20Fprod ({7, 11, 13, 17, 53} : Finset ℕ) (w20Kappa 3 ({53} : Finset ℕ))) ≤
              (3 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => 3 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((3 : ℚ) * ((((186624 : ℚ) / 128843) : ℚ) - w20Fprod ({7, 11, 13, 17, 53} : Finset ℕ) (w20Kappa 3 ({53} : Finset ℕ)))) =
            (3 : ℚ) * (D : ℚ) * ((((186624 : ℚ) / 128843) : ℚ) - w20Fprod ({7, 11, 13, 17, 53} : Finset ℕ) (w20Kappa 3 ({53} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((248832 : ℝ) / 128843) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((248832 : ℚ) / 128843) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((248832 : ℝ) / 128843))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((248832 : ℝ) / 128843)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((248832 : ℝ) / 128843)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((248832 : ℚ) / 128843) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hEdef : (w8Cofactor D 7) * 7 ^ D.factorization 7 = D :=
        Nat.div_mul_cancel (Nat.ordProj_dvd D 7)
      have hE0 : w8Cofactor D 7 ≠ 0 := by
        intro h0
        rw [h0] at hEdef
        simp at hEdef
        exact hDne hEdef.symm
      have hsuppE2 : (w8Cofactor D 7).primeFactors = (insert 53 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 7 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 7).primeFactors = ({3, 11, 13, 17, 53} : Finset ℕ) := by
        rw [hsuppE2]
        decide
      have hDEeq : D = 7 ^ D.factorization 7 * (w8Cofactor D 7) := by
        rw [mul_comm]
        exact (Nat.div_mul_cancel (Nat.ordProj_dvd D 7)).symm
      have hpE : ¬ 7 ∣ (w8Cofactor D 7) := by
        have h0 := w20_exp_cofactor_self (show Nat.Prime 7 by norm_num) hDne
        intro hdvd
        have hpos := (show Nat.Prime 7 by norm_num).factorization_pos_of_dvd hE0 hdvd
        omega
      have hexpMq : ∀ r : ℕ, (M * 53).factorization r = M.factorization r + (if 53 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (53 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 53 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (7 ^ (D.factorization 7 + 1) * (w8Cofactor D 7)).factorization r ≤
          (M * 53).factorization r := by
        intro r
        have hexp1 : ((7 ^ (D.factorization 7 + 1)) * (w8Cofactor D 7)).factorization r =
            (7 ^ (D.factorization 7 + 1)).factorization r + (w8Cofactor D 7).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (7 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 7
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 7, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (53 : ℕ) = 7 by norm_num), add_zero]
          have hDeq2 := hexpD 7 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 53 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 7 + 1), (1 / (7 : ℚ)) ^ k) *
          I (w8Cofactor D 7) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 7 ∈ insert 53 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
        congr 1
        apply Finset.prod_congr rfl
        intro r hr
        rw [Finset.mem_erase] at hr
        rw [w20_exp_cofactor_ne (by norm_num) hDne hr.1]
      have hfbound : (∑ k ∈ Finset.range (D.factorization 7 + 1), (1 / (7 : ℚ)) ^ k) ≤ (((7 : ℚ) / 6) : ℚ) := by
        have h := w20_f_le (show Nat.Prime 7 by norm_num) (D.factorization 7)
        norm_num at h
        exact h
      have hIEnn : (0 : ℚ) ≤ I (w8Cofactor D 7) := by
        unfold I
        positivity
      have htE : (((1492992 : ℚ) / 901901) : ℚ) ≤ I (w8Cofactor D 7) := by
        have hle : (((248832 : ℚ) / 128843) : ℚ) ≤ (((7 : ℚ) / 6) : ℚ) * I (w8Cofactor D 7) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((1492992 : ℚ) / 901901) : ℚ) = (((248832 : ℚ) / 128843) : ℚ) / (((7 : ℚ) / 6) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((7 : ℚ) / 6) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 7) (N := M * 53) (D := D) (E := w8Cofactor D 7)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 7) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 7).primeFactors, ∀ e ∈ (w8Cofactor D 7).divisors, e < 7 →
          e.factorization p ≤ w20Kappa 7 ({3, 53} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 7 ({3, 53} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 7).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 7 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 7 ({3, 53} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 7 ({3, 53} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 7 ({3, 53} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 53 ≤ w20Kappa 7 ({3, 53} : Finset ℕ) 53
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 53 ≤ (w8Cofactor D 7).factorization 53 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 53
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (53 : ℕ) ≠ 7 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => e < 7), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13, 17, 53} : Finset ℕ) (w20Kappa 7 ({3, 53} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 7) (c := 7) (C := ({3, 53} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((1492992 : ℚ) / 901901) : ℚ) - w20Fprod ({3, 11, 13, 17, 53} : Finset ℕ) (w20Kappa 7 ({3, 53} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => 7 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 7
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((248832 : ℚ) / 128843) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0042
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (7 : ℚ) * (D : ℚ) * ((((1492992 : ℚ) / 901901) : ℚ) - w20Fprod ({3, 11, 13, 17, 53} : Finset ℕ) (w20Kappa 7 ({3, 53} : Finset ℕ))) ≤
            (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (7 : ℚ) * (D : ℚ) * ((((1492992 : ℚ) / 901901) : ℚ) - w20Fprod ({3, 11, 13, 17, 53} : Finset ℕ) (w20Kappa 7 ({3, 53} : Finset ℕ))) ≤
              (7 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => 7 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((7 : ℚ) * ((((1492992 : ℚ) / 901901) : ℚ) - w20Fprod ({3, 11, 13, 17, 53} : Finset ℕ) (w20Kappa 7 ({3, 53} : Finset ℕ)))) =
            (7 : ℚ) * (D : ℚ) * ((((1492992 : ℚ) / 901901) : ℚ) - w20Fprod ({3, 11, 13, 17, 53} : Finset ℕ) (w20Kappa 7 ({3, 53} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((248832 : ℝ) / 128843) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((248832 : ℚ) / 128843) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((248832 : ℝ) / 128843))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((248832 : ℝ) / 128843)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((248832 : ℝ) / 128843)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((248832 : ℚ) / 128843) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hEdef : (w8Cofactor D 11) * 11 ^ D.factorization 11 = D :=
        Nat.div_mul_cancel (Nat.ordProj_dvd D 11)
      have hE0 : w8Cofactor D 11 ≠ 0 := by
        intro h0
        rw [h0] at hEdef
        simp at hEdef
        exact hDne hEdef.symm
      have hsuppE2 : (w8Cofactor D 11).primeFactors = (insert 53 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 11 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 11).primeFactors = ({3, 7, 13, 17, 53} : Finset ℕ) := by
        rw [hsuppE2]
        decide
      have hDEeq : D = 11 ^ D.factorization 11 * (w8Cofactor D 11) := by
        rw [mul_comm]
        exact (Nat.div_mul_cancel (Nat.ordProj_dvd D 11)).symm
      have hpE : ¬ 11 ∣ (w8Cofactor D 11) := by
        have h0 := w20_exp_cofactor_self (show Nat.Prime 11 by norm_num) hDne
        intro hdvd
        have hpos := (show Nat.Prime 11 by norm_num).factorization_pos_of_dvd hE0 hdvd
        omega
      have hexpMq : ∀ r : ℕ, (M * 53).factorization r = M.factorization r + (if 53 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (53 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 53 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (11 ^ (D.factorization 11 + 1) * (w8Cofactor D 11)).factorization r ≤
          (M * 53).factorization r := by
        intro r
        have hexp1 : ((11 ^ (D.factorization 11 + 1)) * (w8Cofactor D 11)).factorization r =
            (11 ^ (D.factorization 11 + 1)).factorization r + (w8Cofactor D 11).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (11 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 11
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 11, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (53 : ℕ) = 11 by norm_num), add_zero]
          have hDeq2 := hexpD 11 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 53 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 11 + 1), (1 / (11 : ℚ)) ^ k) *
          I (w8Cofactor D 11) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 11 ∈ insert 53 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
        congr 1
        apply Finset.prod_congr rfl
        intro r hr
        rw [Finset.mem_erase] at hr
        rw [w20_exp_cofactor_ne (by norm_num) hDne hr.1]
      have hfbound : (∑ k ∈ Finset.range (D.factorization 11 + 1), (1 / (11 : ℚ)) ^ k) ≤ (((11 : ℚ) / 10) : ℚ) := by
        have h := w20_f_le (show Nat.Prime 11 by norm_num) (D.factorization 11)
        norm_num at h
        exact h
      have hIEnn : (0 : ℚ) ≤ I (w8Cofactor D 11) := by
        unfold I
        positivity
      have htE : (((2488320 : ℚ) / 1417273) : ℚ) ≤ I (w8Cofactor D 11) := by
        have hle : (((248832 : ℚ) / 128843) : ℚ) ≤ (((11 : ℚ) / 10) : ℚ) * I (w8Cofactor D 11) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((2488320 : ℚ) / 1417273) : ℚ) = (((248832 : ℚ) / 128843) : ℚ) / (((11 : ℚ) / 10) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((11 : ℚ) / 10) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 11) (N := M * 53) (D := D) (E := w8Cofactor D 11)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 11) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 11).primeFactors, ∀ e ∈ (w8Cofactor D 11).divisors, e < 11 →
          e.factorization p ≤ w20Kappa 11 ({3, 53} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 11 ({3, 53} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 11).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 11 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 7 ≤ w20Kappa 11 ({3, 53} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 11 ({3, 53} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 11 ({3, 53} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 53 ≤ w20Kappa 11 ({3, 53} : Finset ℕ) 53
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 53 ≤ (w8Cofactor D 11).factorization 53 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 53
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (53 : ℕ) ≠ 11 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => e < 11), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13, 17, 53} : Finset ℕ) (w20Kappa 11 ({3, 53} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 11) (c := 11) (C := ({3, 53} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((2488320 : ℚ) / 1417273) : ℚ) - w20Fprod ({3, 7, 13, 17, 53} : Finset ℕ) (w20Kappa 11 ({3, 53} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => 11 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 11
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((248832 : ℚ) / 128843) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0043
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (11 : ℚ) * (D : ℚ) * ((((2488320 : ℚ) / 1417273) : ℚ) - w20Fprod ({3, 7, 13, 17, 53} : Finset ℕ) (w20Kappa 11 ({3, 53} : Finset ℕ))) ≤
            (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (11 : ℚ) * (D : ℚ) * ((((2488320 : ℚ) / 1417273) : ℚ) - w20Fprod ({3, 7, 13, 17, 53} : Finset ℕ) (w20Kappa 11 ({3, 53} : Finset ℕ))) ≤
              (11 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => 11 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((11 : ℚ) * ((((2488320 : ℚ) / 1417273) : ℚ) - w20Fprod ({3, 7, 13, 17, 53} : Finset ℕ) (w20Kappa 11 ({3, 53} : Finset ℕ)))) =
            (11 : ℚ) * (D : ℚ) * ((((2488320 : ℚ) / 1417273) : ℚ) - w20Fprod ({3, 7, 13, 17, 53} : Finset ℕ) (w20Kappa 11 ({3, 53} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((248832 : ℝ) / 128843) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((248832 : ℚ) / 128843) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((248832 : ℝ) / 128843))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((248832 : ℝ) / 128843)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((248832 : ℝ) / 128843)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((248832 : ℚ) / 128843) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hEdef : (w8Cofactor D 13) * 13 ^ D.factorization 13 = D :=
        Nat.div_mul_cancel (Nat.ordProj_dvd D 13)
      have hE0 : w8Cofactor D 13 ≠ 0 := by
        intro h0
        rw [h0] at hEdef
        simp at hEdef
        exact hDne hEdef.symm
      have hsuppE2 : (w8Cofactor D 13).primeFactors = (insert 53 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 13 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 13).primeFactors = ({3, 7, 11, 17, 53} : Finset ℕ) := by
        rw [hsuppE2]
        decide
      have hDEeq : D = 13 ^ D.factorization 13 * (w8Cofactor D 13) := by
        rw [mul_comm]
        exact (Nat.div_mul_cancel (Nat.ordProj_dvd D 13)).symm
      have hpE : ¬ 13 ∣ (w8Cofactor D 13) := by
        have h0 := w20_exp_cofactor_self (show Nat.Prime 13 by norm_num) hDne
        intro hdvd
        have hpos := (show Nat.Prime 13 by norm_num).factorization_pos_of_dvd hE0 hdvd
        omega
      have hexpMq : ∀ r : ℕ, (M * 53).factorization r = M.factorization r + (if 53 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (53 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 53 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (13 ^ (D.factorization 13 + 1) * (w8Cofactor D 13)).factorization r ≤
          (M * 53).factorization r := by
        intro r
        have hexp1 : ((13 ^ (D.factorization 13 + 1)) * (w8Cofactor D 13)).factorization r =
            (13 ^ (D.factorization 13 + 1)).factorization r + (w8Cofactor D 13).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (13 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 13
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 13, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (53 : ℕ) = 13 by norm_num), add_zero]
          have hDeq2 := hexpD 13 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 53 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 13 + 1), (1 / (13 : ℚ)) ^ k) *
          I (w8Cofactor D 13) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 13 ∈ insert 53 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
        congr 1
        apply Finset.prod_congr rfl
        intro r hr
        rw [Finset.mem_erase] at hr
        rw [w20_exp_cofactor_ne (by norm_num) hDne hr.1]
      have hfbound : (∑ k ∈ Finset.range (D.factorization 13 + 1), (1 / (13 : ℚ)) ^ k) ≤ (((13 : ℚ) / 12) : ℚ) := by
        have h := w20_f_le (show Nat.Prime 13 by norm_num) (D.factorization 13)
        norm_num at h
        exact h
      have hIEnn : (0 : ℚ) ≤ I (w8Cofactor D 13) := by
        unfold I
        positivity
      have htE : (((2985984 : ℚ) / 1674959) : ℚ) ≤ I (w8Cofactor D 13) := by
        have hle : (((248832 : ℚ) / 128843) : ℚ) ≤ (((13 : ℚ) / 12) : ℚ) * I (w8Cofactor D 13) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((2985984 : ℚ) / 1674959) : ℚ) = (((248832 : ℚ) / 128843) : ℚ) / (((13 : ℚ) / 12) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((13 : ℚ) / 12) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 13) (N := M * 53) (D := D) (E := w8Cofactor D 13)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 13) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 13).primeFactors, ∀ e ∈ (w8Cofactor D 13).divisors, e < 13 →
          e.factorization p ≤ w20Kappa 13 ({3, 53} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 13 ({3, 53} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 13).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 13 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 7 ≤ w20Kappa 13 ({3, 53} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 13 ({3, 53} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 13 ({3, 53} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 53 ≤ w20Kappa 13 ({3, 53} : Finset ℕ) 53
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 53 ≤ (w8Cofactor D 13).factorization 53 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 53
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (53 : ℕ) ≠ 13 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => e < 13), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 11, 17, 53} : Finset ℕ) (w20Kappa 13 ({3, 53} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 13) (c := 13) (C := ({3, 53} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((2985984 : ℚ) / 1674959) : ℚ) - w20Fprod ({3, 7, 11, 17, 53} : Finset ℕ) (w20Kappa 13 ({3, 53} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => 13 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 13
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((248832 : ℚ) / 128843) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0044
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (13 : ℚ) * (D : ℚ) * ((((2985984 : ℚ) / 1674959) : ℚ) - w20Fprod ({3, 7, 11, 17, 53} : Finset ℕ) (w20Kappa 13 ({3, 53} : Finset ℕ))) ≤
            (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (13 : ℚ) * (D : ℚ) * ((((2985984 : ℚ) / 1674959) : ℚ) - w20Fprod ({3, 7, 11, 17, 53} : Finset ℕ) (w20Kappa 13 ({3, 53} : Finset ℕ))) ≤
              (13 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => 13 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((13 : ℚ) * ((((2985984 : ℚ) / 1674959) : ℚ) - w20Fprod ({3, 7, 11, 17, 53} : Finset ℕ) (w20Kappa 13 ({3, 53} : Finset ℕ)))) =
            (13 : ℚ) * (D : ℚ) * ((((2985984 : ℚ) / 1674959) : ℚ) - w20Fprod ({3, 7, 11, 17, 53} : Finset ℕ) (w20Kappa 13 ({3, 53} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((248832 : ℝ) / 128843) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((248832 : ℚ) / 128843) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((248832 : ℝ) / 128843))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((248832 : ℝ) / 128843)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((248832 : ℝ) / 128843)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((248832 : ℚ) / 128843) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hEdef : (w8Cofactor D 17) * 17 ^ D.factorization 17 = D :=
        Nat.div_mul_cancel (Nat.ordProj_dvd D 17)
      have hE0 : w8Cofactor D 17 ≠ 0 := by
        intro h0
        rw [h0] at hEdef
        simp at hEdef
        exact hDne hEdef.symm
      have hsuppE2 : (w8Cofactor D 17).primeFactors = (insert 53 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 17 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 17).primeFactors = ({3, 7, 11, 13, 53} : Finset ℕ) := by
        rw [hsuppE2]
        decide
      have hDEeq : D = 17 ^ D.factorization 17 * (w8Cofactor D 17) := by
        rw [mul_comm]
        exact (Nat.div_mul_cancel (Nat.ordProj_dvd D 17)).symm
      have hpE : ¬ 17 ∣ (w8Cofactor D 17) := by
        have h0 := w20_exp_cofactor_self (show Nat.Prime 17 by norm_num) hDne
        intro hdvd
        have hpos := (show Nat.Prime 17 by norm_num).factorization_pos_of_dvd hE0 hdvd
        omega
      have hexpMq : ∀ r : ℕ, (M * 53).factorization r = M.factorization r + (if 53 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (53 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 53 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (17 ^ (D.factorization 17 + 1) * (w8Cofactor D 17)).factorization r ≤
          (M * 53).factorization r := by
        intro r
        have hexp1 : ((17 ^ (D.factorization 17 + 1)) * (w8Cofactor D 17)).factorization r =
            (17 ^ (D.factorization 17 + 1)).factorization r + (w8Cofactor D 17).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (17 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 17
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 17, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (53 : ℕ) = 17 by norm_num), add_zero]
          have hDeq2 := hexpD 17 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 53 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 17 + 1), (1 / (17 : ℚ)) ^ k) *
          I (w8Cofactor D 17) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 17 ∈ insert 53 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
        congr 1
        apply Finset.prod_congr rfl
        intro r hr
        rw [Finset.mem_erase] at hr
        rw [w20_exp_cofactor_ne (by norm_num) hDne hr.1]
      have hfbound : (∑ k ∈ Finset.range (D.factorization 17 + 1), (1 / (17 : ℚ)) ^ k) ≤ (((17 : ℚ) / 16) : ℚ) := by
        have h := w20_f_le (show Nat.Prime 17 by norm_num) (D.factorization 17)
        norm_num at h
        exact h
      have hIEnn : (0 : ℚ) ≤ I (w8Cofactor D 17) := by
        unfold I
        positivity
      have htE : (((3981312 : ℚ) / 2190331) : ℚ) ≤ I (w8Cofactor D 17) := by
        have hle : (((248832 : ℚ) / 128843) : ℚ) ≤ (((17 : ℚ) / 16) : ℚ) * I (w8Cofactor D 17) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((3981312 : ℚ) / 2190331) : ℚ) = (((248832 : ℚ) / 128843) : ℚ) / (((17 : ℚ) / 16) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((17 : ℚ) / 16) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 17) (N := M * 53) (D := D) (E := w8Cofactor D 17)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 17) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 17).primeFactors, ∀ e ∈ (w8Cofactor D 17).divisors, e < 17 →
          e.factorization p ≤ w20Kappa 17 ({3, 53} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 17 ({3, 53} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 17).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 17 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 7 ≤ w20Kappa 17 ({3, 53} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 17 ({3, 53} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 17 ({3, 53} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 53 ≤ w20Kappa 17 ({3, 53} : Finset ℕ) 53
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 53 ≤ (w8Cofactor D 17).factorization 53 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 53
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (53 : ℕ) ≠ 17 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => e < 17), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 11, 13, 53} : Finset ℕ) (w20Kappa 17 ({3, 53} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 17) (c := 17) (C := ({3, 53} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((3981312 : ℚ) / 2190331) : ℚ) - w20Fprod ({3, 7, 11, 13, 53} : Finset ℕ) (w20Kappa 17 ({3, 53} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => 17 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 17
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((248832 : ℚ) / 128843) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0045
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (17 : ℚ) * (D : ℚ) * ((((3981312 : ℚ) / 2190331) : ℚ) - w20Fprod ({3, 7, 11, 13, 53} : Finset ℕ) (w20Kappa 17 ({3, 53} : Finset ℕ))) ≤
            (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (17 : ℚ) * (D : ℚ) * ((((3981312 : ℚ) / 2190331) : ℚ) - w20Fprod ({3, 7, 11, 13, 53} : Finset ℕ) (w20Kappa 17 ({3, 53} : Finset ℕ))) ≤
              (17 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => 17 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((17 : ℚ) * ((((3981312 : ℚ) / 2190331) : ℚ) - w20Fprod ({3, 7, 11, 13, 53} : Finset ℕ) (w20Kappa 17 ({3, 53} : Finset ℕ)))) =
            (17 : ℚ) * (D : ℚ) * ((((3981312 : ℚ) / 2190331) : ℚ) - w20Fprod ({3, 7, 11, 13, 53} : Finset ℕ) (w20Kappa 17 ({3, 53} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((248832 : ℝ) / 128843) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((248832 : ℚ) / 128843) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((248832 : ℝ) / 128843))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((248832 : ℝ) / 128843)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((248832 : ℝ) / 128843)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((248832 : ℚ) / 128843) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]




open Finset

set_option maxHeartbeats 6400000 in
theorem w20gapA_qd_PV_b1_q59 {M q D D' : ℕ} (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDmem : D ∈ (M * q).properDivisors) (hgt : 100000000 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({3, 7, 11, 13, 17} : Finset ℕ)) (hqmem : q ∈ w12QsA)
    (hb3 : D.factorization 3 ≤ 1) (hqeq : q = 59) :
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
  have hb3eqD : D.factorization 3 = 1 := by omega
  · have htD : (((276480 : ℚ) / 143429) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 59 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 59
          exact le_of_eq hbq.symm
        · show (1 : ℕ) ≤ D.factorization 3
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hf3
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
      have heval : (∏ p ∈ insert 59 ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 59 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((276480 : ℚ) / 143429) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
    rcases hpPV with rfl | rfl | rfl | rfl | rfl
    · have hEdef : (w8Cofactor D 3) * 3 ^ D.factorization 3 = D :=
        Nat.div_mul_cancel (Nat.ordProj_dvd D 3)
      have hE0 : w8Cofactor D 3 ≠ 0 := by
        intro h0
        rw [h0] at hEdef
        simp at hEdef
        exact hDne hEdef.symm
      have hsuppE2 : (w8Cofactor D 3).primeFactors = (insert 59 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 3 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 3).primeFactors = ({7, 11, 13, 17, 59} : Finset ℕ) := by
        rw [hsuppE2]
        decide
      have hDEeq : D = 3 ^ D.factorization 3 * (w8Cofactor D 3) := by
        rw [mul_comm]
        exact (Nat.div_mul_cancel (Nat.ordProj_dvd D 3)).symm
      have hpE : ¬ 3 ∣ (w8Cofactor D 3) := by
        have h0 := w20_exp_cofactor_self (show Nat.Prime 3 by norm_num) hDne
        intro hdvd
        have hpos := (show Nat.Prime 3 by norm_num).factorization_pos_of_dvd hE0 hdvd
        omega
      have hexpMq : ∀ r : ℕ, (M * 59).factorization r = M.factorization r + (if 59 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (59 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 59 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (3 ^ (D.factorization 3 + 1) * (w8Cofactor D 3)).factorization r ≤
          (M * 59).factorization r := by
        intro r
        have hexp1 : ((3 ^ (D.factorization 3 + 1)) * (w8Cofactor D 3)).factorization r =
            (3 ^ (D.factorization 3 + 1)).factorization r + (w8Cofactor D 3).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (3 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 3
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 3, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (59 : ℕ) = 3 by norm_num), add_zero]
          have hDeq2 := hexpD 3 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 59 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 3 + 1), (1 / (3 : ℚ)) ^ k) *
          I (w8Cofactor D 3) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 3 ∈ insert 59 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
        congr 1
        apply Finset.prod_congr rfl
        intro r hr
        rw [Finset.mem_erase] at hr
        rw [w20_exp_cofactor_ne (by norm_num) hDne hr.1]
      have hfbound : (∑ k ∈ Finset.range (D.factorization 3 + 1), (1 / (3 : ℚ)) ^ k) ≤ (((4 : ℚ) / 3) : ℚ) := by
        rw [hb3eqD]
        norm_num [Finset.sum_range_succ]
      have hIEnn : (0 : ℚ) ≤ I (w8Cofactor D 3) := by
        unfold I
        positivity
      have htE : (((207360 : ℚ) / 143429) : ℚ) ≤ I (w8Cofactor D 3) := by
        have hle : (((276480 : ℚ) / 143429) : ℚ) ≤ (((4 : ℚ) / 3) : ℚ) * I (w8Cofactor D 3) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((207360 : ℚ) / 143429) : ℚ) = (((276480 : ℚ) / 143429) : ℚ) / (((4 : ℚ) / 3) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((4 : ℚ) / 3) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 3) (N := M * 59) (D := D) (E := w8Cofactor D 3)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 3) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 3).primeFactors, ∀ e ∈ (w8Cofactor D 3).divisors, e < 3 →
          e.factorization p ≤ w20Kappa 3 ({59} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 ({59} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 3 ({59} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 3 ({59} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 3 ({59} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 59 ≤ w20Kappa 3 ({59} : Finset ℕ) 59
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 59 ≤ (w8Cofactor D 3).factorization 59 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 59
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (59 : ℕ) ≠ 3 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => e < 3), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 11, 13, 17, 59} : Finset ℕ) (w20Kappa 3 ({59} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 3) (c := 3) (C := ({59} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((207360 : ℚ) / 143429) : ℚ) - w20Fprod ({7, 11, 13, 17, 59} : Finset ℕ) (w20Kappa 3 ({59} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => 3 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 3
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((276480 : ℚ) / 143429) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0046
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (3 : ℚ) * (D : ℚ) * ((((207360 : ℚ) / 143429) : ℚ) - w20Fprod ({7, 11, 13, 17, 59} : Finset ℕ) (w20Kappa 3 ({59} : Finset ℕ))) ≤
            (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (3 : ℚ) * (D : ℚ) * ((((207360 : ℚ) / 143429) : ℚ) - w20Fprod ({7, 11, 13, 17, 59} : Finset ℕ) (w20Kappa 3 ({59} : Finset ℕ))) ≤
              (3 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => 3 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((3 : ℚ) * ((((207360 : ℚ) / 143429) : ℚ) - w20Fprod ({7, 11, 13, 17, 59} : Finset ℕ) (w20Kappa 3 ({59} : Finset ℕ)))) =
            (3 : ℚ) * (D : ℚ) * ((((207360 : ℚ) / 143429) : ℚ) - w20Fprod ({7, 11, 13, 17, 59} : Finset ℕ) (w20Kappa 3 ({59} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((276480 : ℝ) / 143429) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((276480 : ℚ) / 143429) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((276480 : ℝ) / 143429))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((276480 : ℝ) / 143429)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((276480 : ℝ) / 143429)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((276480 : ℚ) / 143429) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hEdef : (w8Cofactor D 7) * 7 ^ D.factorization 7 = D :=
        Nat.div_mul_cancel (Nat.ordProj_dvd D 7)
      have hE0 : w8Cofactor D 7 ≠ 0 := by
        intro h0
        rw [h0] at hEdef
        simp at hEdef
        exact hDne hEdef.symm
      have hsuppE2 : (w8Cofactor D 7).primeFactors = (insert 59 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 7 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 7).primeFactors = ({3, 11, 13, 17, 59} : Finset ℕ) := by
        rw [hsuppE2]
        decide
      have hDEeq : D = 7 ^ D.factorization 7 * (w8Cofactor D 7) := by
        rw [mul_comm]
        exact (Nat.div_mul_cancel (Nat.ordProj_dvd D 7)).symm
      have hpE : ¬ 7 ∣ (w8Cofactor D 7) := by
        have h0 := w20_exp_cofactor_self (show Nat.Prime 7 by norm_num) hDne
        intro hdvd
        have hpos := (show Nat.Prime 7 by norm_num).factorization_pos_of_dvd hE0 hdvd
        omega
      have hexpMq : ∀ r : ℕ, (M * 59).factorization r = M.factorization r + (if 59 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (59 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 59 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (7 ^ (D.factorization 7 + 1) * (w8Cofactor D 7)).factorization r ≤
          (M * 59).factorization r := by
        intro r
        have hexp1 : ((7 ^ (D.factorization 7 + 1)) * (w8Cofactor D 7)).factorization r =
            (7 ^ (D.factorization 7 + 1)).factorization r + (w8Cofactor D 7).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (7 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 7
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 7, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (59 : ℕ) = 7 by norm_num), add_zero]
          have hDeq2 := hexpD 7 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 59 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 7 + 1), (1 / (7 : ℚ)) ^ k) *
          I (w8Cofactor D 7) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 7 ∈ insert 59 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
        congr 1
        apply Finset.prod_congr rfl
        intro r hr
        rw [Finset.mem_erase] at hr
        rw [w20_exp_cofactor_ne (by norm_num) hDne hr.1]
      have hfbound : (∑ k ∈ Finset.range (D.factorization 7 + 1), (1 / (7 : ℚ)) ^ k) ≤ (((7 : ℚ) / 6) : ℚ) := by
        have h := w20_f_le (show Nat.Prime 7 by norm_num) (D.factorization 7)
        norm_num at h
        exact h
      have hIEnn : (0 : ℚ) ≤ I (w8Cofactor D 7) := by
        unfold I
        positivity
      have htE : (((1658880 : ℚ) / 1004003) : ℚ) ≤ I (w8Cofactor D 7) := by
        have hle : (((276480 : ℚ) / 143429) : ℚ) ≤ (((7 : ℚ) / 6) : ℚ) * I (w8Cofactor D 7) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((1658880 : ℚ) / 1004003) : ℚ) = (((276480 : ℚ) / 143429) : ℚ) / (((7 : ℚ) / 6) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((7 : ℚ) / 6) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 7) (N := M * 59) (D := D) (E := w8Cofactor D 7)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 7) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 7).primeFactors, ∀ e ∈ (w8Cofactor D 7).divisors, e < 7 →
          e.factorization p ≤ w20Kappa 7 ({3, 59} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 7 ({3, 59} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 7).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 7 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 7 ({3, 59} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 7 ({3, 59} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 7 ({3, 59} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 59 ≤ w20Kappa 7 ({3, 59} : Finset ℕ) 59
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 59 ≤ (w8Cofactor D 7).factorization 59 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 59
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (59 : ℕ) ≠ 7 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => e < 7), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13, 17, 59} : Finset ℕ) (w20Kappa 7 ({3, 59} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 7) (c := 7) (C := ({3, 59} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((1658880 : ℚ) / 1004003) : ℚ) - w20Fprod ({3, 11, 13, 17, 59} : Finset ℕ) (w20Kappa 7 ({3, 59} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => 7 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 7
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((276480 : ℚ) / 143429) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0047
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (7 : ℚ) * (D : ℚ) * ((((1658880 : ℚ) / 1004003) : ℚ) - w20Fprod ({3, 11, 13, 17, 59} : Finset ℕ) (w20Kappa 7 ({3, 59} : Finset ℕ))) ≤
            (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (7 : ℚ) * (D : ℚ) * ((((1658880 : ℚ) / 1004003) : ℚ) - w20Fprod ({3, 11, 13, 17, 59} : Finset ℕ) (w20Kappa 7 ({3, 59} : Finset ℕ))) ≤
              (7 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => 7 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((7 : ℚ) * ((((1658880 : ℚ) / 1004003) : ℚ) - w20Fprod ({3, 11, 13, 17, 59} : Finset ℕ) (w20Kappa 7 ({3, 59} : Finset ℕ)))) =
            (7 : ℚ) * (D : ℚ) * ((((1658880 : ℚ) / 1004003) : ℚ) - w20Fprod ({3, 11, 13, 17, 59} : Finset ℕ) (w20Kappa 7 ({3, 59} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((276480 : ℝ) / 143429) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((276480 : ℚ) / 143429) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((276480 : ℝ) / 143429))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((276480 : ℝ) / 143429)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((276480 : ℝ) / 143429)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((276480 : ℚ) / 143429) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hEdef : (w8Cofactor D 11) * 11 ^ D.factorization 11 = D :=
        Nat.div_mul_cancel (Nat.ordProj_dvd D 11)
      have hE0 : w8Cofactor D 11 ≠ 0 := by
        intro h0
        rw [h0] at hEdef
        simp at hEdef
        exact hDne hEdef.symm
      have hsuppE2 : (w8Cofactor D 11).primeFactors = (insert 59 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 11 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 11).primeFactors = ({3, 7, 13, 17, 59} : Finset ℕ) := by
        rw [hsuppE2]
        decide
      have hDEeq : D = 11 ^ D.factorization 11 * (w8Cofactor D 11) := by
        rw [mul_comm]
        exact (Nat.div_mul_cancel (Nat.ordProj_dvd D 11)).symm
      have hpE : ¬ 11 ∣ (w8Cofactor D 11) := by
        have h0 := w20_exp_cofactor_self (show Nat.Prime 11 by norm_num) hDne
        intro hdvd
        have hpos := (show Nat.Prime 11 by norm_num).factorization_pos_of_dvd hE0 hdvd
        omega
      have hexpMq : ∀ r : ℕ, (M * 59).factorization r = M.factorization r + (if 59 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (59 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 59 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (11 ^ (D.factorization 11 + 1) * (w8Cofactor D 11)).factorization r ≤
          (M * 59).factorization r := by
        intro r
        have hexp1 : ((11 ^ (D.factorization 11 + 1)) * (w8Cofactor D 11)).factorization r =
            (11 ^ (D.factorization 11 + 1)).factorization r + (w8Cofactor D 11).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (11 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 11
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 11, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (59 : ℕ) = 11 by norm_num), add_zero]
          have hDeq2 := hexpD 11 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 59 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 11 + 1), (1 / (11 : ℚ)) ^ k) *
          I (w8Cofactor D 11) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 11 ∈ insert 59 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
        congr 1
        apply Finset.prod_congr rfl
        intro r hr
        rw [Finset.mem_erase] at hr
        rw [w20_exp_cofactor_ne (by norm_num) hDne hr.1]
      have hfbound : (∑ k ∈ Finset.range (D.factorization 11 + 1), (1 / (11 : ℚ)) ^ k) ≤ (((11 : ℚ) / 10) : ℚ) := by
        have h := w20_f_le (show Nat.Prime 11 by norm_num) (D.factorization 11)
        norm_num at h
        exact h
      have hIEnn : (0 : ℚ) ≤ I (w8Cofactor D 11) := by
        unfold I
        positivity
      have htE : (((2764800 : ℚ) / 1577719) : ℚ) ≤ I (w8Cofactor D 11) := by
        have hle : (((276480 : ℚ) / 143429) : ℚ) ≤ (((11 : ℚ) / 10) : ℚ) * I (w8Cofactor D 11) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((2764800 : ℚ) / 1577719) : ℚ) = (((276480 : ℚ) / 143429) : ℚ) / (((11 : ℚ) / 10) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((11 : ℚ) / 10) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 11) (N := M * 59) (D := D) (E := w8Cofactor D 11)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 11) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 11).primeFactors, ∀ e ∈ (w8Cofactor D 11).divisors, e < 11 →
          e.factorization p ≤ w20Kappa 11 ({3, 59} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 11 ({3, 59} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 11).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 11 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 7 ≤ w20Kappa 11 ({3, 59} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 11 ({3, 59} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 11 ({3, 59} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 59 ≤ w20Kappa 11 ({3, 59} : Finset ℕ) 59
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 59 ≤ (w8Cofactor D 11).factorization 59 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 59
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (59 : ℕ) ≠ 11 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => e < 11), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13, 17, 59} : Finset ℕ) (w20Kappa 11 ({3, 59} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 11) (c := 11) (C := ({3, 59} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((2764800 : ℚ) / 1577719) : ℚ) - w20Fprod ({3, 7, 13, 17, 59} : Finset ℕ) (w20Kappa 11 ({3, 59} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => 11 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 11
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((276480 : ℚ) / 143429) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0048
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (11 : ℚ) * (D : ℚ) * ((((2764800 : ℚ) / 1577719) : ℚ) - w20Fprod ({3, 7, 13, 17, 59} : Finset ℕ) (w20Kappa 11 ({3, 59} : Finset ℕ))) ≤
            (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (11 : ℚ) * (D : ℚ) * ((((2764800 : ℚ) / 1577719) : ℚ) - w20Fprod ({3, 7, 13, 17, 59} : Finset ℕ) (w20Kappa 11 ({3, 59} : Finset ℕ))) ≤
              (11 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => 11 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((11 : ℚ) * ((((2764800 : ℚ) / 1577719) : ℚ) - w20Fprod ({3, 7, 13, 17, 59} : Finset ℕ) (w20Kappa 11 ({3, 59} : Finset ℕ)))) =
            (11 : ℚ) * (D : ℚ) * ((((2764800 : ℚ) / 1577719) : ℚ) - w20Fprod ({3, 7, 13, 17, 59} : Finset ℕ) (w20Kappa 11 ({3, 59} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((276480 : ℝ) / 143429) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((276480 : ℚ) / 143429) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((276480 : ℝ) / 143429))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((276480 : ℝ) / 143429)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((276480 : ℝ) / 143429)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((276480 : ℚ) / 143429) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hEdef : (w8Cofactor D 13) * 13 ^ D.factorization 13 = D :=
        Nat.div_mul_cancel (Nat.ordProj_dvd D 13)
      have hE0 : w8Cofactor D 13 ≠ 0 := by
        intro h0
        rw [h0] at hEdef
        simp at hEdef
        exact hDne hEdef.symm
      have hsuppE2 : (w8Cofactor D 13).primeFactors = (insert 59 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 13 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 13).primeFactors = ({3, 7, 11, 17, 59} : Finset ℕ) := by
        rw [hsuppE2]
        decide
      have hDEeq : D = 13 ^ D.factorization 13 * (w8Cofactor D 13) := by
        rw [mul_comm]
        exact (Nat.div_mul_cancel (Nat.ordProj_dvd D 13)).symm
      have hpE : ¬ 13 ∣ (w8Cofactor D 13) := by
        have h0 := w20_exp_cofactor_self (show Nat.Prime 13 by norm_num) hDne
        intro hdvd
        have hpos := (show Nat.Prime 13 by norm_num).factorization_pos_of_dvd hE0 hdvd
        omega
      have hexpMq : ∀ r : ℕ, (M * 59).factorization r = M.factorization r + (if 59 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (59 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 59 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (13 ^ (D.factorization 13 + 1) * (w8Cofactor D 13)).factorization r ≤
          (M * 59).factorization r := by
        intro r
        have hexp1 : ((13 ^ (D.factorization 13 + 1)) * (w8Cofactor D 13)).factorization r =
            (13 ^ (D.factorization 13 + 1)).factorization r + (w8Cofactor D 13).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (13 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 13
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 13, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (59 : ℕ) = 13 by norm_num), add_zero]
          have hDeq2 := hexpD 13 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 59 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 13 + 1), (1 / (13 : ℚ)) ^ k) *
          I (w8Cofactor D 13) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 13 ∈ insert 59 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
        congr 1
        apply Finset.prod_congr rfl
        intro r hr
        rw [Finset.mem_erase] at hr
        rw [w20_exp_cofactor_ne (by norm_num) hDne hr.1]
      have hfbound : (∑ k ∈ Finset.range (D.factorization 13 + 1), (1 / (13 : ℚ)) ^ k) ≤ (((13 : ℚ) / 12) : ℚ) := by
        have h := w20_f_le (show Nat.Prime 13 by norm_num) (D.factorization 13)
        norm_num at h
        exact h
      have hIEnn : (0 : ℚ) ≤ I (w8Cofactor D 13) := by
        unfold I
        positivity
      have htE : (((3317760 : ℚ) / 1864577) : ℚ) ≤ I (w8Cofactor D 13) := by
        have hle : (((276480 : ℚ) / 143429) : ℚ) ≤ (((13 : ℚ) / 12) : ℚ) * I (w8Cofactor D 13) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((3317760 : ℚ) / 1864577) : ℚ) = (((276480 : ℚ) / 143429) : ℚ) / (((13 : ℚ) / 12) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((13 : ℚ) / 12) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 13) (N := M * 59) (D := D) (E := w8Cofactor D 13)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 13) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 13).primeFactors, ∀ e ∈ (w8Cofactor D 13).divisors, e < 13 →
          e.factorization p ≤ w20Kappa 13 ({3, 59} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 13 ({3, 59} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 13).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 13 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 7 ≤ w20Kappa 13 ({3, 59} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 13 ({3, 59} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 13 ({3, 59} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 59 ≤ w20Kappa 13 ({3, 59} : Finset ℕ) 59
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 59 ≤ (w8Cofactor D 13).factorization 59 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 59
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (59 : ℕ) ≠ 13 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => e < 13), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 11, 17, 59} : Finset ℕ) (w20Kappa 13 ({3, 59} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 13) (c := 13) (C := ({3, 59} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((3317760 : ℚ) / 1864577) : ℚ) - w20Fprod ({3, 7, 11, 17, 59} : Finset ℕ) (w20Kappa 13 ({3, 59} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => 13 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 13
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((276480 : ℚ) / 143429) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0049
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (13 : ℚ) * (D : ℚ) * ((((3317760 : ℚ) / 1864577) : ℚ) - w20Fprod ({3, 7, 11, 17, 59} : Finset ℕ) (w20Kappa 13 ({3, 59} : Finset ℕ))) ≤
            (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (13 : ℚ) * (D : ℚ) * ((((3317760 : ℚ) / 1864577) : ℚ) - w20Fprod ({3, 7, 11, 17, 59} : Finset ℕ) (w20Kappa 13 ({3, 59} : Finset ℕ))) ≤
              (13 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => 13 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((13 : ℚ) * ((((3317760 : ℚ) / 1864577) : ℚ) - w20Fprod ({3, 7, 11, 17, 59} : Finset ℕ) (w20Kappa 13 ({3, 59} : Finset ℕ)))) =
            (13 : ℚ) * (D : ℚ) * ((((3317760 : ℚ) / 1864577) : ℚ) - w20Fprod ({3, 7, 11, 17, 59} : Finset ℕ) (w20Kappa 13 ({3, 59} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((276480 : ℝ) / 143429) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((276480 : ℚ) / 143429) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((276480 : ℝ) / 143429))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((276480 : ℝ) / 143429)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((276480 : ℝ) / 143429)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((276480 : ℚ) / 143429) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hEdef : (w8Cofactor D 17) * 17 ^ D.factorization 17 = D :=
        Nat.div_mul_cancel (Nat.ordProj_dvd D 17)
      have hE0 : w8Cofactor D 17 ≠ 0 := by
        intro h0
        rw [h0] at hEdef
        simp at hEdef
        exact hDne hEdef.symm
      have hsuppE2 : (w8Cofactor D 17).primeFactors = (insert 59 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 17 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 17).primeFactors = ({3, 7, 11, 13, 59} : Finset ℕ) := by
        rw [hsuppE2]
        decide
      have hDEeq : D = 17 ^ D.factorization 17 * (w8Cofactor D 17) := by
        rw [mul_comm]
        exact (Nat.div_mul_cancel (Nat.ordProj_dvd D 17)).symm
      have hpE : ¬ 17 ∣ (w8Cofactor D 17) := by
        have h0 := w20_exp_cofactor_self (show Nat.Prime 17 by norm_num) hDne
        intro hdvd
        have hpos := (show Nat.Prime 17 by norm_num).factorization_pos_of_dvd hE0 hdvd
        omega
      have hexpMq : ∀ r : ℕ, (M * 59).factorization r = M.factorization r + (if 59 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (59 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 59 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (17 ^ (D.factorization 17 + 1) * (w8Cofactor D 17)).factorization r ≤
          (M * 59).factorization r := by
        intro r
        have hexp1 : ((17 ^ (D.factorization 17 + 1)) * (w8Cofactor D 17)).factorization r =
            (17 ^ (D.factorization 17 + 1)).factorization r + (w8Cofactor D 17).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (17 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 17
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 17, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (59 : ℕ) = 17 by norm_num), add_zero]
          have hDeq2 := hexpD 17 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 59 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 17 + 1), (1 / (17 : ℚ)) ^ k) *
          I (w8Cofactor D 17) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 17 ∈ insert 59 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
        congr 1
        apply Finset.prod_congr rfl
        intro r hr
        rw [Finset.mem_erase] at hr
        rw [w20_exp_cofactor_ne (by norm_num) hDne hr.1]
      have hfbound : (∑ k ∈ Finset.range (D.factorization 17 + 1), (1 / (17 : ℚ)) ^ k) ≤ (((17 : ℚ) / 16) : ℚ) := by
        have h := w20_f_le (show Nat.Prime 17 by norm_num) (D.factorization 17)
        norm_num at h
        exact h
      have hIEnn : (0 : ℚ) ≤ I (w8Cofactor D 17) := by
        unfold I
        positivity
      have htE : (((4423680 : ℚ) / 2438293) : ℚ) ≤ I (w8Cofactor D 17) := by
        have hle : (((276480 : ℚ) / 143429) : ℚ) ≤ (((17 : ℚ) / 16) : ℚ) * I (w8Cofactor D 17) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((4423680 : ℚ) / 2438293) : ℚ) = (((276480 : ℚ) / 143429) : ℚ) / (((17 : ℚ) / 16) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((17 : ℚ) / 16) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 17) (N := M * 59) (D := D) (E := w8Cofactor D 17)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 17) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 17).primeFactors, ∀ e ∈ (w8Cofactor D 17).divisors, e < 17 →
          e.factorization p ≤ w20Kappa 17 ({3, 59} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 17 ({3, 59} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 17).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 17 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 7 ≤ w20Kappa 17 ({3, 59} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 17 ({3, 59} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 17 ({3, 59} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 59 ≤ w20Kappa 17 ({3, 59} : Finset ℕ) 59
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 59 ≤ (w8Cofactor D 17).factorization 59 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 59
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (59 : ℕ) ≠ 17 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => e < 17), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 11, 13, 59} : Finset ℕ) (w20Kappa 17 ({3, 59} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 17) (c := 17) (C := ({3, 59} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((4423680 : ℚ) / 2438293) : ℚ) - w20Fprod ({3, 7, 11, 13, 59} : Finset ℕ) (w20Kappa 17 ({3, 59} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => 17 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 17
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((276480 : ℚ) / 143429) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0050
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (17 : ℚ) * (D : ℚ) * ((((4423680 : ℚ) / 2438293) : ℚ) - w20Fprod ({3, 7, 11, 13, 59} : Finset ℕ) (w20Kappa 17 ({3, 59} : Finset ℕ))) ≤
            (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (17 : ℚ) * (D : ℚ) * ((((4423680 : ℚ) / 2438293) : ℚ) - w20Fprod ({3, 7, 11, 13, 59} : Finset ℕ) (w20Kappa 17 ({3, 59} : Finset ℕ))) ≤
              (17 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => 17 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((17 : ℚ) * ((((4423680 : ℚ) / 2438293) : ℚ) - w20Fprod ({3, 7, 11, 13, 59} : Finset ℕ) (w20Kappa 17 ({3, 59} : Finset ℕ)))) =
            (17 : ℚ) * (D : ℚ) * ((((4423680 : ℚ) / 2438293) : ℚ) - w20Fprod ({3, 7, 11, 13, 59} : Finset ℕ) (w20Kappa 17 ({3, 59} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((276480 : ℝ) / 143429) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((276480 : ℚ) / 143429) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((276480 : ℝ) / 143429))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((276480 : ℝ) / 143429)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((276480 : ℝ) / 143429)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((276480 : ℚ) / 143429) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]




open Finset

set_option maxHeartbeats 6400000 in
theorem w20gapA_qd_PV_b1_q61 {M q D D' : ℕ} (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDmem : D ∈ (M * q).properDivisors) (hgt : 100000000 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({3, 7, 11, 13, 17} : Finset ℕ)) (hqmem : q ∈ w12QsA)
    (hb3 : D.factorization 3 ≤ 1) (hqeq : q = 61) :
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
  have hb3eqD : D.factorization 3 = 1 := by omega
  · have htD : (((285696 : ℚ) / 148291) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 61 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 61
          exact le_of_eq hbq.symm
        · show (1 : ℕ) ≤ D.factorization 3
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hf3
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
      have heval : (∏ p ∈ insert 61 ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 61 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((285696 : ℚ) / 148291) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
    rcases hpPV with rfl | rfl | rfl | rfl | rfl
    · have hEdef : (w8Cofactor D 3) * 3 ^ D.factorization 3 = D :=
        Nat.div_mul_cancel (Nat.ordProj_dvd D 3)
      have hE0 : w8Cofactor D 3 ≠ 0 := by
        intro h0
        rw [h0] at hEdef
        simp at hEdef
        exact hDne hEdef.symm
      have hsuppE2 : (w8Cofactor D 3).primeFactors = (insert 61 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 3 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 3).primeFactors = ({7, 11, 13, 17, 61} : Finset ℕ) := by
        rw [hsuppE2]
        decide
      have hDEeq : D = 3 ^ D.factorization 3 * (w8Cofactor D 3) := by
        rw [mul_comm]
        exact (Nat.div_mul_cancel (Nat.ordProj_dvd D 3)).symm
      have hpE : ¬ 3 ∣ (w8Cofactor D 3) := by
        have h0 := w20_exp_cofactor_self (show Nat.Prime 3 by norm_num) hDne
        intro hdvd
        have hpos := (show Nat.Prime 3 by norm_num).factorization_pos_of_dvd hE0 hdvd
        omega
      have hexpMq : ∀ r : ℕ, (M * 61).factorization r = M.factorization r + (if 61 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (61 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 61 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (3 ^ (D.factorization 3 + 1) * (w8Cofactor D 3)).factorization r ≤
          (M * 61).factorization r := by
        intro r
        have hexp1 : ((3 ^ (D.factorization 3 + 1)) * (w8Cofactor D 3)).factorization r =
            (3 ^ (D.factorization 3 + 1)).factorization r + (w8Cofactor D 3).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (3 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 3
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 3, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (61 : ℕ) = 3 by norm_num), add_zero]
          have hDeq2 := hexpD 3 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 61 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 3 + 1), (1 / (3 : ℚ)) ^ k) *
          I (w8Cofactor D 3) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 3 ∈ insert 61 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
        congr 1
        apply Finset.prod_congr rfl
        intro r hr
        rw [Finset.mem_erase] at hr
        rw [w20_exp_cofactor_ne (by norm_num) hDne hr.1]
      have hfbound : (∑ k ∈ Finset.range (D.factorization 3 + 1), (1 / (3 : ℚ)) ^ k) ≤ (((4 : ℚ) / 3) : ℚ) := by
        rw [hb3eqD]
        norm_num [Finset.sum_range_succ]
      have hIEnn : (0 : ℚ) ≤ I (w8Cofactor D 3) := by
        unfold I
        positivity
      have htE : (((214272 : ℚ) / 148291) : ℚ) ≤ I (w8Cofactor D 3) := by
        have hle : (((285696 : ℚ) / 148291) : ℚ) ≤ (((4 : ℚ) / 3) : ℚ) * I (w8Cofactor D 3) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((214272 : ℚ) / 148291) : ℚ) = (((285696 : ℚ) / 148291) : ℚ) / (((4 : ℚ) / 3) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((4 : ℚ) / 3) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 3) (N := M * 61) (D := D) (E := w8Cofactor D 3)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 3) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 3).primeFactors, ∀ e ∈ (w8Cofactor D 3).divisors, e < 3 →
          e.factorization p ≤ w20Kappa 3 ({61} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 ({61} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 3 ({61} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 3 ({61} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 3 ({61} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 61 ≤ w20Kappa 3 ({61} : Finset ℕ) 61
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 61 ≤ (w8Cofactor D 3).factorization 61 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 61
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (61 : ℕ) ≠ 3 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => e < 3), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 11, 13, 17, 61} : Finset ℕ) (w20Kappa 3 ({61} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 3) (c := 3) (C := ({61} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((214272 : ℚ) / 148291) : ℚ) - w20Fprod ({7, 11, 13, 17, 61} : Finset ℕ) (w20Kappa 3 ({61} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => 3 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 3
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((285696 : ℚ) / 148291) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0051
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (3 : ℚ) * (D : ℚ) * ((((214272 : ℚ) / 148291) : ℚ) - w20Fprod ({7, 11, 13, 17, 61} : Finset ℕ) (w20Kappa 3 ({61} : Finset ℕ))) ≤
            (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (3 : ℚ) * (D : ℚ) * ((((214272 : ℚ) / 148291) : ℚ) - w20Fprod ({7, 11, 13, 17, 61} : Finset ℕ) (w20Kappa 3 ({61} : Finset ℕ))) ≤
              (3 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => 3 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((3 : ℚ) * ((((214272 : ℚ) / 148291) : ℚ) - w20Fprod ({7, 11, 13, 17, 61} : Finset ℕ) (w20Kappa 3 ({61} : Finset ℕ)))) =
            (3 : ℚ) * (D : ℚ) * ((((214272 : ℚ) / 148291) : ℚ) - w20Fprod ({7, 11, 13, 17, 61} : Finset ℕ) (w20Kappa 3 ({61} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((285696 : ℝ) / 148291) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((285696 : ℚ) / 148291) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((285696 : ℝ) / 148291))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((285696 : ℝ) / 148291)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((285696 : ℝ) / 148291)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((285696 : ℚ) / 148291) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hEdef : (w8Cofactor D 7) * 7 ^ D.factorization 7 = D :=
        Nat.div_mul_cancel (Nat.ordProj_dvd D 7)
      have hE0 : w8Cofactor D 7 ≠ 0 := by
        intro h0
        rw [h0] at hEdef
        simp at hEdef
        exact hDne hEdef.symm
      have hsuppE2 : (w8Cofactor D 7).primeFactors = (insert 61 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 7 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 7).primeFactors = ({3, 11, 13, 17, 61} : Finset ℕ) := by
        rw [hsuppE2]
        decide
      have hDEeq : D = 7 ^ D.factorization 7 * (w8Cofactor D 7) := by
        rw [mul_comm]
        exact (Nat.div_mul_cancel (Nat.ordProj_dvd D 7)).symm
      have hpE : ¬ 7 ∣ (w8Cofactor D 7) := by
        have h0 := w20_exp_cofactor_self (show Nat.Prime 7 by norm_num) hDne
        intro hdvd
        have hpos := (show Nat.Prime 7 by norm_num).factorization_pos_of_dvd hE0 hdvd
        omega
      have hexpMq : ∀ r : ℕ, (M * 61).factorization r = M.factorization r + (if 61 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (61 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 61 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (7 ^ (D.factorization 7 + 1) * (w8Cofactor D 7)).factorization r ≤
          (M * 61).factorization r := by
        intro r
        have hexp1 : ((7 ^ (D.factorization 7 + 1)) * (w8Cofactor D 7)).factorization r =
            (7 ^ (D.factorization 7 + 1)).factorization r + (w8Cofactor D 7).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (7 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 7
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 7, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (61 : ℕ) = 7 by norm_num), add_zero]
          have hDeq2 := hexpD 7 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 61 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 7 + 1), (1 / (7 : ℚ)) ^ k) *
          I (w8Cofactor D 7) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 7 ∈ insert 61 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
        congr 1
        apply Finset.prod_congr rfl
        intro r hr
        rw [Finset.mem_erase] at hr
        rw [w20_exp_cofactor_ne (by norm_num) hDne hr.1]
      have hfbound : (∑ k ∈ Finset.range (D.factorization 7 + 1), (1 / (7 : ℚ)) ^ k) ≤ (((7 : ℚ) / 6) : ℚ) := by
        have h := w20_f_le (show Nat.Prime 7 by norm_num) (D.factorization 7)
        norm_num at h
        exact h
      have hIEnn : (0 : ℚ) ≤ I (w8Cofactor D 7) := by
        unfold I
        positivity
      have htE : (((1714176 : ℚ) / 1038037) : ℚ) ≤ I (w8Cofactor D 7) := by
        have hle : (((285696 : ℚ) / 148291) : ℚ) ≤ (((7 : ℚ) / 6) : ℚ) * I (w8Cofactor D 7) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((1714176 : ℚ) / 1038037) : ℚ) = (((285696 : ℚ) / 148291) : ℚ) / (((7 : ℚ) / 6) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((7 : ℚ) / 6) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 7) (N := M * 61) (D := D) (E := w8Cofactor D 7)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 7) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 7).primeFactors, ∀ e ∈ (w8Cofactor D 7).divisors, e < 7 →
          e.factorization p ≤ w20Kappa 7 ({3, 61} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 7 ({3, 61} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 7).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 7 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 7 ({3, 61} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 7 ({3, 61} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 7 ({3, 61} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 61 ≤ w20Kappa 7 ({3, 61} : Finset ℕ) 61
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 61 ≤ (w8Cofactor D 7).factorization 61 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 61
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (61 : ℕ) ≠ 7 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => e < 7), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13, 17, 61} : Finset ℕ) (w20Kappa 7 ({3, 61} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 7) (c := 7) (C := ({3, 61} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((1714176 : ℚ) / 1038037) : ℚ) - w20Fprod ({3, 11, 13, 17, 61} : Finset ℕ) (w20Kappa 7 ({3, 61} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => 7 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 7
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((285696 : ℚ) / 148291) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0052
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (7 : ℚ) * (D : ℚ) * ((((1714176 : ℚ) / 1038037) : ℚ) - w20Fprod ({3, 11, 13, 17, 61} : Finset ℕ) (w20Kappa 7 ({3, 61} : Finset ℕ))) ≤
            (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (7 : ℚ) * (D : ℚ) * ((((1714176 : ℚ) / 1038037) : ℚ) - w20Fprod ({3, 11, 13, 17, 61} : Finset ℕ) (w20Kappa 7 ({3, 61} : Finset ℕ))) ≤
              (7 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => 7 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((7 : ℚ) * ((((1714176 : ℚ) / 1038037) : ℚ) - w20Fprod ({3, 11, 13, 17, 61} : Finset ℕ) (w20Kappa 7 ({3, 61} : Finset ℕ)))) =
            (7 : ℚ) * (D : ℚ) * ((((1714176 : ℚ) / 1038037) : ℚ) - w20Fprod ({3, 11, 13, 17, 61} : Finset ℕ) (w20Kappa 7 ({3, 61} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((285696 : ℝ) / 148291) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((285696 : ℚ) / 148291) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((285696 : ℝ) / 148291))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((285696 : ℝ) / 148291)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((285696 : ℝ) / 148291)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((285696 : ℚ) / 148291) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hEdef : (w8Cofactor D 11) * 11 ^ D.factorization 11 = D :=
        Nat.div_mul_cancel (Nat.ordProj_dvd D 11)
      have hE0 : w8Cofactor D 11 ≠ 0 := by
        intro h0
        rw [h0] at hEdef
        simp at hEdef
        exact hDne hEdef.symm
      have hsuppE2 : (w8Cofactor D 11).primeFactors = (insert 61 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 11 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 11).primeFactors = ({3, 7, 13, 17, 61} : Finset ℕ) := by
        rw [hsuppE2]
        decide
      have hDEeq : D = 11 ^ D.factorization 11 * (w8Cofactor D 11) := by
        rw [mul_comm]
        exact (Nat.div_mul_cancel (Nat.ordProj_dvd D 11)).symm
      have hpE : ¬ 11 ∣ (w8Cofactor D 11) := by
        have h0 := w20_exp_cofactor_self (show Nat.Prime 11 by norm_num) hDne
        intro hdvd
        have hpos := (show Nat.Prime 11 by norm_num).factorization_pos_of_dvd hE0 hdvd
        omega
      have hexpMq : ∀ r : ℕ, (M * 61).factorization r = M.factorization r + (if 61 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (61 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 61 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (11 ^ (D.factorization 11 + 1) * (w8Cofactor D 11)).factorization r ≤
          (M * 61).factorization r := by
        intro r
        have hexp1 : ((11 ^ (D.factorization 11 + 1)) * (w8Cofactor D 11)).factorization r =
            (11 ^ (D.factorization 11 + 1)).factorization r + (w8Cofactor D 11).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (11 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 11
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 11, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (61 : ℕ) = 11 by norm_num), add_zero]
          have hDeq2 := hexpD 11 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 61 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 11 + 1), (1 / (11 : ℚ)) ^ k) *
          I (w8Cofactor D 11) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 11 ∈ insert 61 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
        congr 1
        apply Finset.prod_congr rfl
        intro r hr
        rw [Finset.mem_erase] at hr
        rw [w20_exp_cofactor_ne (by norm_num) hDne hr.1]
      have hfbound : (∑ k ∈ Finset.range (D.factorization 11 + 1), (1 / (11 : ℚ)) ^ k) ≤ (((11 : ℚ) / 10) : ℚ) := by
        have h := w20_f_le (show Nat.Prime 11 by norm_num) (D.factorization 11)
        norm_num at h
        exact h
      have hIEnn : (0 : ℚ) ≤ I (w8Cofactor D 11) := by
        unfold I
        positivity
      have htE : (((2856960 : ℚ) / 1631201) : ℚ) ≤ I (w8Cofactor D 11) := by
        have hle : (((285696 : ℚ) / 148291) : ℚ) ≤ (((11 : ℚ) / 10) : ℚ) * I (w8Cofactor D 11) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((2856960 : ℚ) / 1631201) : ℚ) = (((285696 : ℚ) / 148291) : ℚ) / (((11 : ℚ) / 10) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((11 : ℚ) / 10) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 11) (N := M * 61) (D := D) (E := w8Cofactor D 11)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 11) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 11).primeFactors, ∀ e ∈ (w8Cofactor D 11).divisors, e < 11 →
          e.factorization p ≤ w20Kappa 11 ({3, 61} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 11 ({3, 61} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 11).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 11 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 7 ≤ w20Kappa 11 ({3, 61} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 11 ({3, 61} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 11 ({3, 61} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 61 ≤ w20Kappa 11 ({3, 61} : Finset ℕ) 61
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 61 ≤ (w8Cofactor D 11).factorization 61 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 61
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (61 : ℕ) ≠ 11 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => e < 11), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13, 17, 61} : Finset ℕ) (w20Kappa 11 ({3, 61} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 11) (c := 11) (C := ({3, 61} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((2856960 : ℚ) / 1631201) : ℚ) - w20Fprod ({3, 7, 13, 17, 61} : Finset ℕ) (w20Kappa 11 ({3, 61} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => 11 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 11
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((285696 : ℚ) / 148291) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0053
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (11 : ℚ) * (D : ℚ) * ((((2856960 : ℚ) / 1631201) : ℚ) - w20Fprod ({3, 7, 13, 17, 61} : Finset ℕ) (w20Kappa 11 ({3, 61} : Finset ℕ))) ≤
            (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (11 : ℚ) * (D : ℚ) * ((((2856960 : ℚ) / 1631201) : ℚ) - w20Fprod ({3, 7, 13, 17, 61} : Finset ℕ) (w20Kappa 11 ({3, 61} : Finset ℕ))) ≤
              (11 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => 11 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((11 : ℚ) * ((((2856960 : ℚ) / 1631201) : ℚ) - w20Fprod ({3, 7, 13, 17, 61} : Finset ℕ) (w20Kappa 11 ({3, 61} : Finset ℕ)))) =
            (11 : ℚ) * (D : ℚ) * ((((2856960 : ℚ) / 1631201) : ℚ) - w20Fprod ({3, 7, 13, 17, 61} : Finset ℕ) (w20Kappa 11 ({3, 61} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((285696 : ℝ) / 148291) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((285696 : ℚ) / 148291) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((285696 : ℝ) / 148291))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((285696 : ℝ) / 148291)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((285696 : ℝ) / 148291)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((285696 : ℚ) / 148291) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hEdef : (w8Cofactor D 13) * 13 ^ D.factorization 13 = D :=
        Nat.div_mul_cancel (Nat.ordProj_dvd D 13)
      have hE0 : w8Cofactor D 13 ≠ 0 := by
        intro h0
        rw [h0] at hEdef
        simp at hEdef
        exact hDne hEdef.symm
      have hsuppE2 : (w8Cofactor D 13).primeFactors = (insert 61 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 13 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 13).primeFactors = ({3, 7, 11, 17, 61} : Finset ℕ) := by
        rw [hsuppE2]
        decide
      have hDEeq : D = 13 ^ D.factorization 13 * (w8Cofactor D 13) := by
        rw [mul_comm]
        exact (Nat.div_mul_cancel (Nat.ordProj_dvd D 13)).symm
      have hpE : ¬ 13 ∣ (w8Cofactor D 13) := by
        have h0 := w20_exp_cofactor_self (show Nat.Prime 13 by norm_num) hDne
        intro hdvd
        have hpos := (show Nat.Prime 13 by norm_num).factorization_pos_of_dvd hE0 hdvd
        omega
      have hexpMq : ∀ r : ℕ, (M * 61).factorization r = M.factorization r + (if 61 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (61 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 61 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (13 ^ (D.factorization 13 + 1) * (w8Cofactor D 13)).factorization r ≤
          (M * 61).factorization r := by
        intro r
        have hexp1 : ((13 ^ (D.factorization 13 + 1)) * (w8Cofactor D 13)).factorization r =
            (13 ^ (D.factorization 13 + 1)).factorization r + (w8Cofactor D 13).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (13 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 13
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 13, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (61 : ℕ) = 13 by norm_num), add_zero]
          have hDeq2 := hexpD 13 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 61 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 13 + 1), (1 / (13 : ℚ)) ^ k) *
          I (w8Cofactor D 13) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 13 ∈ insert 61 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
        congr 1
        apply Finset.prod_congr rfl
        intro r hr
        rw [Finset.mem_erase] at hr
        rw [w20_exp_cofactor_ne (by norm_num) hDne hr.1]
      have hfbound : (∑ k ∈ Finset.range (D.factorization 13 + 1), (1 / (13 : ℚ)) ^ k) ≤ (((13 : ℚ) / 12) : ℚ) := by
        have h := w20_f_le (show Nat.Prime 13 by norm_num) (D.factorization 13)
        norm_num at h
        exact h
      have hIEnn : (0 : ℚ) ≤ I (w8Cofactor D 13) := by
        unfold I
        positivity
      have htE : (((3428352 : ℚ) / 1927783) : ℚ) ≤ I (w8Cofactor D 13) := by
        have hle : (((285696 : ℚ) / 148291) : ℚ) ≤ (((13 : ℚ) / 12) : ℚ) * I (w8Cofactor D 13) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((3428352 : ℚ) / 1927783) : ℚ) = (((285696 : ℚ) / 148291) : ℚ) / (((13 : ℚ) / 12) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((13 : ℚ) / 12) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 13) (N := M * 61) (D := D) (E := w8Cofactor D 13)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 13) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 13).primeFactors, ∀ e ∈ (w8Cofactor D 13).divisors, e < 13 →
          e.factorization p ≤ w20Kappa 13 ({3, 61} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 13 ({3, 61} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 13).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 13 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 7 ≤ w20Kappa 13 ({3, 61} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 13 ({3, 61} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 13 ({3, 61} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 61 ≤ w20Kappa 13 ({3, 61} : Finset ℕ) 61
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 61 ≤ (w8Cofactor D 13).factorization 61 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 61
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (61 : ℕ) ≠ 13 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => e < 13), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 11, 17, 61} : Finset ℕ) (w20Kappa 13 ({3, 61} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 13) (c := 13) (C := ({3, 61} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((3428352 : ℚ) / 1927783) : ℚ) - w20Fprod ({3, 7, 11, 17, 61} : Finset ℕ) (w20Kappa 13 ({3, 61} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => 13 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 13
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((285696 : ℚ) / 148291) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0054
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (13 : ℚ) * (D : ℚ) * ((((3428352 : ℚ) / 1927783) : ℚ) - w20Fprod ({3, 7, 11, 17, 61} : Finset ℕ) (w20Kappa 13 ({3, 61} : Finset ℕ))) ≤
            (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (13 : ℚ) * (D : ℚ) * ((((3428352 : ℚ) / 1927783) : ℚ) - w20Fprod ({3, 7, 11, 17, 61} : Finset ℕ) (w20Kappa 13 ({3, 61} : Finset ℕ))) ≤
              (13 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => 13 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((13 : ℚ) * ((((3428352 : ℚ) / 1927783) : ℚ) - w20Fprod ({3, 7, 11, 17, 61} : Finset ℕ) (w20Kappa 13 ({3, 61} : Finset ℕ)))) =
            (13 : ℚ) * (D : ℚ) * ((((3428352 : ℚ) / 1927783) : ℚ) - w20Fprod ({3, 7, 11, 17, 61} : Finset ℕ) (w20Kappa 13 ({3, 61} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((285696 : ℝ) / 148291) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((285696 : ℚ) / 148291) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((285696 : ℝ) / 148291))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((285696 : ℝ) / 148291)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((285696 : ℝ) / 148291)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((285696 : ℚ) / 148291) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hEdef : (w8Cofactor D 17) * 17 ^ D.factorization 17 = D :=
        Nat.div_mul_cancel (Nat.ordProj_dvd D 17)
      have hE0 : w8Cofactor D 17 ≠ 0 := by
        intro h0
        rw [h0] at hEdef
        simp at hEdef
        exact hDne hEdef.symm
      have hsuppE2 : (w8Cofactor D 17).primeFactors = (insert 61 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 17 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 17).primeFactors = ({3, 7, 11, 13, 61} : Finset ℕ) := by
        rw [hsuppE2]
        decide
      have hDEeq : D = 17 ^ D.factorization 17 * (w8Cofactor D 17) := by
        rw [mul_comm]
        exact (Nat.div_mul_cancel (Nat.ordProj_dvd D 17)).symm
      have hpE : ¬ 17 ∣ (w8Cofactor D 17) := by
        have h0 := w20_exp_cofactor_self (show Nat.Prime 17 by norm_num) hDne
        intro hdvd
        have hpos := (show Nat.Prime 17 by norm_num).factorization_pos_of_dvd hE0 hdvd
        omega
      have hexpMq : ∀ r : ℕ, (M * 61).factorization r = M.factorization r + (if 61 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (61 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 61 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (17 ^ (D.factorization 17 + 1) * (w8Cofactor D 17)).factorization r ≤
          (M * 61).factorization r := by
        intro r
        have hexp1 : ((17 ^ (D.factorization 17 + 1)) * (w8Cofactor D 17)).factorization r =
            (17 ^ (D.factorization 17 + 1)).factorization r + (w8Cofactor D 17).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (17 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 17
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 17, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (61 : ℕ) = 17 by norm_num), add_zero]
          have hDeq2 := hexpD 17 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 61 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 17 + 1), (1 / (17 : ℚ)) ^ k) *
          I (w8Cofactor D 17) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 17 ∈ insert 61 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
        congr 1
        apply Finset.prod_congr rfl
        intro r hr
        rw [Finset.mem_erase] at hr
        rw [w20_exp_cofactor_ne (by norm_num) hDne hr.1]
      have hfbound : (∑ k ∈ Finset.range (D.factorization 17 + 1), (1 / (17 : ℚ)) ^ k) ≤ (((17 : ℚ) / 16) : ℚ) := by
        have h := w20_f_le (show Nat.Prime 17 by norm_num) (D.factorization 17)
        norm_num at h
        exact h
      have hIEnn : (0 : ℚ) ≤ I (w8Cofactor D 17) := by
        unfold I
        positivity
      have htE : (((4571136 : ℚ) / 2520947) : ℚ) ≤ I (w8Cofactor D 17) := by
        have hle : (((285696 : ℚ) / 148291) : ℚ) ≤ (((17 : ℚ) / 16) : ℚ) * I (w8Cofactor D 17) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((4571136 : ℚ) / 2520947) : ℚ) = (((285696 : ℚ) / 148291) : ℚ) / (((17 : ℚ) / 16) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((17 : ℚ) / 16) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 17) (N := M * 61) (D := D) (E := w8Cofactor D 17)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 17) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 17).primeFactors, ∀ e ∈ (w8Cofactor D 17).divisors, e < 17 →
          e.factorization p ≤ w20Kappa 17 ({3, 61} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 17 ({3, 61} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 17).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 17 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 7 ≤ w20Kappa 17 ({3, 61} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 17 ({3, 61} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 17 ({3, 61} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 61 ≤ w20Kappa 17 ({3, 61} : Finset ℕ) 61
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 61 ≤ (w8Cofactor D 17).factorization 61 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 61
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (61 : ℕ) ≠ 17 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => e < 17), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 11, 13, 61} : Finset ℕ) (w20Kappa 17 ({3, 61} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 17) (c := 17) (C := ({3, 61} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((4571136 : ℚ) / 2520947) : ℚ) - w20Fprod ({3, 7, 11, 13, 61} : Finset ℕ) (w20Kappa 17 ({3, 61} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => 17 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 17
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((285696 : ℚ) / 148291) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0055
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (17 : ℚ) * (D : ℚ) * ((((4571136 : ℚ) / 2520947) : ℚ) - w20Fprod ({3, 7, 11, 13, 61} : Finset ℕ) (w20Kappa 17 ({3, 61} : Finset ℕ))) ≤
            (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (17 : ℚ) * (D : ℚ) * ((((4571136 : ℚ) / 2520947) : ℚ) - w20Fprod ({3, 7, 11, 13, 61} : Finset ℕ) (w20Kappa 17 ({3, 61} : Finset ℕ))) ≤
              (17 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => 17 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((17 : ℚ) * ((((4571136 : ℚ) / 2520947) : ℚ) - w20Fprod ({3, 7, 11, 13, 61} : Finset ℕ) (w20Kappa 17 ({3, 61} : Finset ℕ)))) =
            (17 : ℚ) * (D : ℚ) * ((((4571136 : ℚ) / 2520947) : ℚ) - w20Fprod ({3, 7, 11, 13, 61} : Finset ℕ) (w20Kappa 17 ({3, 61} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((285696 : ℝ) / 148291) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((285696 : ℚ) / 148291) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((285696 : ℝ) / 148291))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((285696 : ℝ) / 148291)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((285696 : ℝ) / 148291)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((285696 : ℚ) / 148291) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]

end Erdos470
