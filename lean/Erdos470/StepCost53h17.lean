import Erdos470.StepCost53h0
import Erdos470.StepCost53h3
import Mathlib.Tactic

namespace Erdos470



open Finset

set_option maxHeartbeats 6400000 in
theorem w20gapA_qd_PV_b1_q19 {M q D D' : ℕ} (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDmem : D ∈ (M * q).properDivisors) (hgt : 100000000 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({3, 7, 11, 13, 17} : Finset ℕ)) (hqmem : q ∈ w12QsA)
    (hb3 : D.factorization 3 ≤ 1) (hqeq : q = 19) :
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
  · have htD : (((92160 : ℚ) / 46189) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 19 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 19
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
      have heval : (∏ p ∈ insert 19 ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 19 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((92160 : ℚ) / 46189) := by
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
      have hsuppE2 : (w8Cofactor D 3).primeFactors = (insert 19 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 3 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 3).primeFactors = ({7, 11, 13, 17, 19} : Finset ℕ) := by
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
      have hexpMq : ∀ r : ℕ, (M * 19).factorization r = M.factorization r + (if 19 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (19 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 19 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (3 ^ (D.factorization 3 + 1) * (w8Cofactor D 3)).factorization r ≤
          (M * 19).factorization r := by
        intro r
        have hexp1 : ((3 ^ (D.factorization 3 + 1)) * (w8Cofactor D 3)).factorization r =
            (3 ^ (D.factorization 3 + 1)).factorization r + (w8Cofactor D 3).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (3 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 3
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 3, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (19 : ℕ) = 3 by norm_num), add_zero]
          have hDeq2 := hexpD 3 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 19 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 3 + 1), (1 / (3 : ℚ)) ^ k) *
          I (w8Cofactor D 3) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 3 ∈ insert 19 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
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
      have htE : (((69120 : ℚ) / 46189) : ℚ) ≤ I (w8Cofactor D 3) := by
        have hle : (((92160 : ℚ) / 46189) : ℚ) ≤ (((4 : ℚ) / 3) : ℚ) * I (w8Cofactor D 3) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((69120 : ℚ) / 46189) : ℚ) = (((92160 : ℚ) / 46189) : ℚ) / (((4 : ℚ) / 3) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((4 : ℚ) / 3) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 3) (N := M * 19) (D := D) (E := w8Cofactor D 3)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 3) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 3).primeFactors, ∀ e ∈ (w8Cofactor D 3).divisors, e < 3 →
          e.factorization p ≤ w20Kappa 3 ({19} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 ({19} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 3 ({19} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 3 ({19} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 3 ({19} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 19 ≤ w20Kappa 3 ({19} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 19 ≤ (w8Cofactor D 3).factorization 19 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 19
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (19 : ℕ) ≠ 3 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => e < 3), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 11, 13, 17, 19} : Finset ℕ) (w20Kappa 3 ({19} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 3) (c := 3) (C := ({19} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((69120 : ℚ) / 46189) : ℚ) - w20Fprod ({7, 11, 13, 17, 19} : Finset ℕ) (w20Kappa 3 ({19} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => 3 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 3
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((92160 : ℚ) / 46189) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0001
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (3 : ℚ) * (D : ℚ) * ((((69120 : ℚ) / 46189) : ℚ) - w20Fprod ({7, 11, 13, 17, 19} : Finset ℕ) (w20Kappa 3 ({19} : Finset ℕ))) ≤
            (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (3 : ℚ) * (D : ℚ) * ((((69120 : ℚ) / 46189) : ℚ) - w20Fprod ({7, 11, 13, 17, 19} : Finset ℕ) (w20Kappa 3 ({19} : Finset ℕ))) ≤
              (3 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => 3 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((3 : ℚ) * ((((69120 : ℚ) / 46189) : ℚ) - w20Fprod ({7, 11, 13, 17, 19} : Finset ℕ) (w20Kappa 3 ({19} : Finset ℕ)))) =
            (3 : ℚ) * (D : ℚ) * ((((69120 : ℚ) / 46189) : ℚ) - w20Fprod ({7, 11, 13, 17, 19} : Finset ℕ) (w20Kappa 3 ({19} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((92160 : ℝ) / 46189) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((92160 : ℚ) / 46189) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((92160 : ℝ) / 46189))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((92160 : ℝ) / 46189)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((92160 : ℝ) / 46189)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((92160 : ℚ) / 46189) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have hsuppE2 : (w8Cofactor D 7).primeFactors = (insert 19 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 7 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 7).primeFactors = ({3, 11, 13, 17, 19} : Finset ℕ) := by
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
      have hexpMq : ∀ r : ℕ, (M * 19).factorization r = M.factorization r + (if 19 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (19 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 19 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (7 ^ (D.factorization 7 + 1) * (w8Cofactor D 7)).factorization r ≤
          (M * 19).factorization r := by
        intro r
        have hexp1 : ((7 ^ (D.factorization 7 + 1)) * (w8Cofactor D 7)).factorization r =
            (7 ^ (D.factorization 7 + 1)).factorization r + (w8Cofactor D 7).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (7 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 7
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 7, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (19 : ℕ) = 7 by norm_num), add_zero]
          have hDeq2 := hexpD 7 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 19 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 7 + 1), (1 / (7 : ℚ)) ^ k) *
          I (w8Cofactor D 7) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 7 ∈ insert 19 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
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
      have htE : (((552960 : ℚ) / 323323) : ℚ) ≤ I (w8Cofactor D 7) := by
        have hle : (((92160 : ℚ) / 46189) : ℚ) ≤ (((7 : ℚ) / 6) : ℚ) * I (w8Cofactor D 7) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((552960 : ℚ) / 323323) : ℚ) = (((92160 : ℚ) / 46189) : ℚ) / (((7 : ℚ) / 6) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((7 : ℚ) / 6) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 7) (N := M * 19) (D := D) (E := w8Cofactor D 7)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 7) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 7).primeFactors, ∀ e ∈ (w8Cofactor D 7).divisors, e < 7 →
          e.factorization p ≤ w20Kappa 7 ({3, 19} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 7 ({3, 19} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 7).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 7 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 7 ({3, 19} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 7 ({3, 19} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 7 ({3, 19} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 19 ≤ w20Kappa 7 ({3, 19} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 19 ≤ (w8Cofactor D 7).factorization 19 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 19
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (19 : ℕ) ≠ 7 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => e < 7), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13, 17, 19} : Finset ℕ) (w20Kappa 7 ({3, 19} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 7) (c := 7) (C := ({3, 19} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((552960 : ℚ) / 323323) : ℚ) - w20Fprod ({3, 11, 13, 17, 19} : Finset ℕ) (w20Kappa 7 ({3, 19} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => 7 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 7
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((92160 : ℚ) / 46189) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0002
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (7 : ℚ) * (D : ℚ) * ((((552960 : ℚ) / 323323) : ℚ) - w20Fprod ({3, 11, 13, 17, 19} : Finset ℕ) (w20Kappa 7 ({3, 19} : Finset ℕ))) ≤
            (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (7 : ℚ) * (D : ℚ) * ((((552960 : ℚ) / 323323) : ℚ) - w20Fprod ({3, 11, 13, 17, 19} : Finset ℕ) (w20Kappa 7 ({3, 19} : Finset ℕ))) ≤
              (7 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => 7 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((7 : ℚ) * ((((552960 : ℚ) / 323323) : ℚ) - w20Fprod ({3, 11, 13, 17, 19} : Finset ℕ) (w20Kappa 7 ({3, 19} : Finset ℕ)))) =
            (7 : ℚ) * (D : ℚ) * ((((552960 : ℚ) / 323323) : ℚ) - w20Fprod ({3, 11, 13, 17, 19} : Finset ℕ) (w20Kappa 7 ({3, 19} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((92160 : ℝ) / 46189) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((92160 : ℚ) / 46189) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((92160 : ℝ) / 46189))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((92160 : ℝ) / 46189)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((92160 : ℝ) / 46189)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((92160 : ℚ) / 46189) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have hsuppE2 : (w8Cofactor D 11).primeFactors = (insert 19 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 11 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 11).primeFactors = ({3, 7, 13, 17, 19} : Finset ℕ) := by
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
      have hexpMq : ∀ r : ℕ, (M * 19).factorization r = M.factorization r + (if 19 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (19 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 19 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (11 ^ (D.factorization 11 + 1) * (w8Cofactor D 11)).factorization r ≤
          (M * 19).factorization r := by
        intro r
        have hexp1 : ((11 ^ (D.factorization 11 + 1)) * (w8Cofactor D 11)).factorization r =
            (11 ^ (D.factorization 11 + 1)).factorization r + (w8Cofactor D 11).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (11 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 11
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 11, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (19 : ℕ) = 11 by norm_num), add_zero]
          have hDeq2 := hexpD 11 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 19 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 11 + 1), (1 / (11 : ℚ)) ^ k) *
          I (w8Cofactor D 11) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 11 ∈ insert 19 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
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
      have htE : (((921600 : ℚ) / 508079) : ℚ) ≤ I (w8Cofactor D 11) := by
        have hle : (((92160 : ℚ) / 46189) : ℚ) ≤ (((11 : ℚ) / 10) : ℚ) * I (w8Cofactor D 11) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((921600 : ℚ) / 508079) : ℚ) = (((92160 : ℚ) / 46189) : ℚ) / (((11 : ℚ) / 10) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((11 : ℚ) / 10) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 11) (N := M * 19) (D := D) (E := w8Cofactor D 11)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 11) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 11).primeFactors, ∀ e ∈ (w8Cofactor D 11).divisors, e < 11 →
          e.factorization p ≤ w20Kappa 11 ({3, 19} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 11 ({3, 19} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 11).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 11 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 7 ≤ w20Kappa 11 ({3, 19} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 11 ({3, 19} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 11 ({3, 19} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 19 ≤ w20Kappa 11 ({3, 19} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 19 ≤ (w8Cofactor D 11).factorization 19 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 19
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (19 : ℕ) ≠ 11 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => e < 11), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13, 17, 19} : Finset ℕ) (w20Kappa 11 ({3, 19} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 11) (c := 11) (C := ({3, 19} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((921600 : ℚ) / 508079) : ℚ) - w20Fprod ({3, 7, 13, 17, 19} : Finset ℕ) (w20Kappa 11 ({3, 19} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => 11 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 11
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((92160 : ℚ) / 46189) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0003
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (11 : ℚ) * (D : ℚ) * ((((921600 : ℚ) / 508079) : ℚ) - w20Fprod ({3, 7, 13, 17, 19} : Finset ℕ) (w20Kappa 11 ({3, 19} : Finset ℕ))) ≤
            (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (11 : ℚ) * (D : ℚ) * ((((921600 : ℚ) / 508079) : ℚ) - w20Fprod ({3, 7, 13, 17, 19} : Finset ℕ) (w20Kappa 11 ({3, 19} : Finset ℕ))) ≤
              (11 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => 11 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((11 : ℚ) * ((((921600 : ℚ) / 508079) : ℚ) - w20Fprod ({3, 7, 13, 17, 19} : Finset ℕ) (w20Kappa 11 ({3, 19} : Finset ℕ)))) =
            (11 : ℚ) * (D : ℚ) * ((((921600 : ℚ) / 508079) : ℚ) - w20Fprod ({3, 7, 13, 17, 19} : Finset ℕ) (w20Kappa 11 ({3, 19} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((92160 : ℝ) / 46189) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((92160 : ℚ) / 46189) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((92160 : ℝ) / 46189))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((92160 : ℝ) / 46189)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((92160 : ℝ) / 46189)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((92160 : ℚ) / 46189) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have hsuppE2 : (w8Cofactor D 13).primeFactors = (insert 19 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 13 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 13).primeFactors = ({3, 7, 11, 17, 19} : Finset ℕ) := by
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
      have hexpMq : ∀ r : ℕ, (M * 19).factorization r = M.factorization r + (if 19 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (19 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 19 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (13 ^ (D.factorization 13 + 1) * (w8Cofactor D 13)).factorization r ≤
          (M * 19).factorization r := by
        intro r
        have hexp1 : ((13 ^ (D.factorization 13 + 1)) * (w8Cofactor D 13)).factorization r =
            (13 ^ (D.factorization 13 + 1)).factorization r + (w8Cofactor D 13).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (13 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 13
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 13, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (19 : ℕ) = 13 by norm_num), add_zero]
          have hDeq2 := hexpD 13 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 19 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 13 + 1), (1 / (13 : ℚ)) ^ k) *
          I (w8Cofactor D 13) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 13 ∈ insert 19 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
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
      have htE : (((1105920 : ℚ) / 600457) : ℚ) ≤ I (w8Cofactor D 13) := by
        have hle : (((92160 : ℚ) / 46189) : ℚ) ≤ (((13 : ℚ) / 12) : ℚ) * I (w8Cofactor D 13) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((1105920 : ℚ) / 600457) : ℚ) = (((92160 : ℚ) / 46189) : ℚ) / (((13 : ℚ) / 12) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((13 : ℚ) / 12) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 13) (N := M * 19) (D := D) (E := w8Cofactor D 13)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 13) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 13).primeFactors, ∀ e ∈ (w8Cofactor D 13).divisors, e < 13 →
          e.factorization p ≤ w20Kappa 13 ({3, 19} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 13 ({3, 19} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 13).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 13 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 7 ≤ w20Kappa 13 ({3, 19} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 13 ({3, 19} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 13 ({3, 19} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 19 ≤ w20Kappa 13 ({3, 19} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 19 ≤ (w8Cofactor D 13).factorization 19 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 19
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (19 : ℕ) ≠ 13 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => e < 13), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 11, 17, 19} : Finset ℕ) (w20Kappa 13 ({3, 19} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 13) (c := 13) (C := ({3, 19} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((1105920 : ℚ) / 600457) : ℚ) - w20Fprod ({3, 7, 11, 17, 19} : Finset ℕ) (w20Kappa 13 ({3, 19} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => 13 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 13
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((92160 : ℚ) / 46189) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0004
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (13 : ℚ) * (D : ℚ) * ((((1105920 : ℚ) / 600457) : ℚ) - w20Fprod ({3, 7, 11, 17, 19} : Finset ℕ) (w20Kappa 13 ({3, 19} : Finset ℕ))) ≤
            (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (13 : ℚ) * (D : ℚ) * ((((1105920 : ℚ) / 600457) : ℚ) - w20Fprod ({3, 7, 11, 17, 19} : Finset ℕ) (w20Kappa 13 ({3, 19} : Finset ℕ))) ≤
              (13 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => 13 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((13 : ℚ) * ((((1105920 : ℚ) / 600457) : ℚ) - w20Fprod ({3, 7, 11, 17, 19} : Finset ℕ) (w20Kappa 13 ({3, 19} : Finset ℕ)))) =
            (13 : ℚ) * (D : ℚ) * ((((1105920 : ℚ) / 600457) : ℚ) - w20Fprod ({3, 7, 11, 17, 19} : Finset ℕ) (w20Kappa 13 ({3, 19} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((92160 : ℝ) / 46189) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((92160 : ℚ) / 46189) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((92160 : ℝ) / 46189))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((92160 : ℝ) / 46189)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((92160 : ℝ) / 46189)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((92160 : ℚ) / 46189) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have hsuppE2 : (w8Cofactor D 17).primeFactors = (insert 19 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 17 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 17).primeFactors = ({3, 7, 11, 13, 19} : Finset ℕ) := by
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
      have hexpMq : ∀ r : ℕ, (M * 19).factorization r = M.factorization r + (if 19 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (19 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 19 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (17 ^ (D.factorization 17 + 1) * (w8Cofactor D 17)).factorization r ≤
          (M * 19).factorization r := by
        intro r
        have hexp1 : ((17 ^ (D.factorization 17 + 1)) * (w8Cofactor D 17)).factorization r =
            (17 ^ (D.factorization 17 + 1)).factorization r + (w8Cofactor D 17).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (17 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 17
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 17, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (19 : ℕ) = 17 by norm_num), add_zero]
          have hDeq2 := hexpD 17 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 19 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 17 + 1), (1 / (17 : ℚ)) ^ k) *
          I (w8Cofactor D 17) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 17 ∈ insert 19 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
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
      have htE : (((1474560 : ℚ) / 785213) : ℚ) ≤ I (w8Cofactor D 17) := by
        have hle : (((92160 : ℚ) / 46189) : ℚ) ≤ (((17 : ℚ) / 16) : ℚ) * I (w8Cofactor D 17) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((1474560 : ℚ) / 785213) : ℚ) = (((92160 : ℚ) / 46189) : ℚ) / (((17 : ℚ) / 16) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((17 : ℚ) / 16) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 17) (N := M * 19) (D := D) (E := w8Cofactor D 17)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 17) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 17).primeFactors, ∀ e ∈ (w8Cofactor D 17).divisors, e < 17 →
          e.factorization p ≤ w20Kappa 17 ({3, 19} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 17 ({3, 19} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 17).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 17 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 7 ≤ w20Kappa 17 ({3, 19} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 17 ({3, 19} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 17 ({3, 19} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 19 ≤ w20Kappa 17 ({3, 19} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 19 ≤ (w8Cofactor D 17).factorization 19 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 19
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (19 : ℕ) ≠ 17 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => e < 17), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 11, 13, 19} : Finset ℕ) (w20Kappa 17 ({3, 19} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 17) (c := 17) (C := ({3, 19} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((1474560 : ℚ) / 785213) : ℚ) - w20Fprod ({3, 7, 11, 13, 19} : Finset ℕ) (w20Kappa 17 ({3, 19} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => 17 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 17
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((92160 : ℚ) / 46189) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0005
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (17 : ℚ) * (D : ℚ) * ((((1474560 : ℚ) / 785213) : ℚ) - w20Fprod ({3, 7, 11, 13, 19} : Finset ℕ) (w20Kappa 17 ({3, 19} : Finset ℕ))) ≤
            (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (17 : ℚ) * (D : ℚ) * ((((1474560 : ℚ) / 785213) : ℚ) - w20Fprod ({3, 7, 11, 13, 19} : Finset ℕ) (w20Kappa 17 ({3, 19} : Finset ℕ))) ≤
              (17 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => 17 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((17 : ℚ) * ((((1474560 : ℚ) / 785213) : ℚ) - w20Fprod ({3, 7, 11, 13, 19} : Finset ℕ) (w20Kappa 17 ({3, 19} : Finset ℕ)))) =
            (17 : ℚ) * (D : ℚ) * ((((1474560 : ℚ) / 785213) : ℚ) - w20Fprod ({3, 7, 11, 13, 19} : Finset ℕ) (w20Kappa 17 ({3, 19} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((92160 : ℝ) / 46189) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((92160 : ℚ) / 46189) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((92160 : ℝ) / 46189))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((92160 : ℝ) / 46189)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((92160 : ℝ) / 46189)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((92160 : ℚ) / 46189) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]




open Finset

set_option maxHeartbeats 6400000 in
theorem w20gapA_qd_PV_b1_q23 {M q D D' : ℕ} (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDmem : D ∈ (M * q).properDivisors) (hgt : 100000000 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({3, 7, 11, 13, 17} : Finset ℕ)) (hqmem : q ∈ w12QsA)
    (hb3 : D.factorization 3 ≤ 1) (hqeq : q = 23) :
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
  · have htD : (((110592 : ℚ) / 55913) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 23 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 23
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
      have heval : (∏ p ∈ insert 23 ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 23 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((110592 : ℚ) / 55913) := by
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
      have hsuppE2 : (w8Cofactor D 3).primeFactors = (insert 23 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 3 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 3).primeFactors = ({7, 11, 13, 17, 23} : Finset ℕ) := by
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
      have hexpMq : ∀ r : ℕ, (M * 23).factorization r = M.factorization r + (if 23 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (23 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 23 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (3 ^ (D.factorization 3 + 1) * (w8Cofactor D 3)).factorization r ≤
          (M * 23).factorization r := by
        intro r
        have hexp1 : ((3 ^ (D.factorization 3 + 1)) * (w8Cofactor D 3)).factorization r =
            (3 ^ (D.factorization 3 + 1)).factorization r + (w8Cofactor D 3).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (3 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 3
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 3, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (23 : ℕ) = 3 by norm_num), add_zero]
          have hDeq2 := hexpD 3 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 23 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 3 + 1), (1 / (3 : ℚ)) ^ k) *
          I (w8Cofactor D 3) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 3 ∈ insert 23 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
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
      have htE : (((82944 : ℚ) / 55913) : ℚ) ≤ I (w8Cofactor D 3) := by
        have hle : (((110592 : ℚ) / 55913) : ℚ) ≤ (((4 : ℚ) / 3) : ℚ) * I (w8Cofactor D 3) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((82944 : ℚ) / 55913) : ℚ) = (((110592 : ℚ) / 55913) : ℚ) / (((4 : ℚ) / 3) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((4 : ℚ) / 3) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 3) (N := M * 23) (D := D) (E := w8Cofactor D 3)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 3) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 3).primeFactors, ∀ e ∈ (w8Cofactor D 3).divisors, e < 3 →
          e.factorization p ≤ w20Kappa 3 ({23} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 ({23} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 3 ({23} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 3 ({23} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 3 ({23} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 23 ≤ w20Kappa 3 ({23} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 23 ≤ (w8Cofactor D 3).factorization 23 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 23
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (23 : ℕ) ≠ 3 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => e < 3), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 11, 13, 17, 23} : Finset ℕ) (w20Kappa 3 ({23} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 3) (c := 3) (C := ({23} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((82944 : ℚ) / 55913) : ℚ) - w20Fprod ({7, 11, 13, 17, 23} : Finset ℕ) (w20Kappa 3 ({23} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => 3 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 3
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((110592 : ℚ) / 55913) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0006
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (3 : ℚ) * (D : ℚ) * ((((82944 : ℚ) / 55913) : ℚ) - w20Fprod ({7, 11, 13, 17, 23} : Finset ℕ) (w20Kappa 3 ({23} : Finset ℕ))) ≤
            (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (3 : ℚ) * (D : ℚ) * ((((82944 : ℚ) / 55913) : ℚ) - w20Fprod ({7, 11, 13, 17, 23} : Finset ℕ) (w20Kappa 3 ({23} : Finset ℕ))) ≤
              (3 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => 3 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((3 : ℚ) * ((((82944 : ℚ) / 55913) : ℚ) - w20Fprod ({7, 11, 13, 17, 23} : Finset ℕ) (w20Kappa 3 ({23} : Finset ℕ)))) =
            (3 : ℚ) * (D : ℚ) * ((((82944 : ℚ) / 55913) : ℚ) - w20Fprod ({7, 11, 13, 17, 23} : Finset ℕ) (w20Kappa 3 ({23} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((110592 : ℝ) / 55913) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((110592 : ℚ) / 55913) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((110592 : ℝ) / 55913))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((110592 : ℝ) / 55913)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((110592 : ℝ) / 55913)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((110592 : ℚ) / 55913) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have hsuppE2 : (w8Cofactor D 7).primeFactors = (insert 23 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 7 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 7).primeFactors = ({3, 11, 13, 17, 23} : Finset ℕ) := by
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
      have hexpMq : ∀ r : ℕ, (M * 23).factorization r = M.factorization r + (if 23 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (23 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 23 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (7 ^ (D.factorization 7 + 1) * (w8Cofactor D 7)).factorization r ≤
          (M * 23).factorization r := by
        intro r
        have hexp1 : ((7 ^ (D.factorization 7 + 1)) * (w8Cofactor D 7)).factorization r =
            (7 ^ (D.factorization 7 + 1)).factorization r + (w8Cofactor D 7).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (7 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 7
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 7, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (23 : ℕ) = 7 by norm_num), add_zero]
          have hDeq2 := hexpD 7 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 23 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 7 + 1), (1 / (7 : ℚ)) ^ k) *
          I (w8Cofactor D 7) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 7 ∈ insert 23 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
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
      have htE : (((663552 : ℚ) / 391391) : ℚ) ≤ I (w8Cofactor D 7) := by
        have hle : (((110592 : ℚ) / 55913) : ℚ) ≤ (((7 : ℚ) / 6) : ℚ) * I (w8Cofactor D 7) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((663552 : ℚ) / 391391) : ℚ) = (((110592 : ℚ) / 55913) : ℚ) / (((7 : ℚ) / 6) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((7 : ℚ) / 6) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 7) (N := M * 23) (D := D) (E := w8Cofactor D 7)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 7) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 7).primeFactors, ∀ e ∈ (w8Cofactor D 7).divisors, e < 7 →
          e.factorization p ≤ w20Kappa 7 ({3, 23} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 7 ({3, 23} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 7).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 7 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 7 ({3, 23} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 7 ({3, 23} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 7 ({3, 23} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 23 ≤ w20Kappa 7 ({3, 23} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 23 ≤ (w8Cofactor D 7).factorization 23 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 23
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (23 : ℕ) ≠ 7 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => e < 7), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13, 17, 23} : Finset ℕ) (w20Kappa 7 ({3, 23} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 7) (c := 7) (C := ({3, 23} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((663552 : ℚ) / 391391) : ℚ) - w20Fprod ({3, 11, 13, 17, 23} : Finset ℕ) (w20Kappa 7 ({3, 23} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => 7 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 7
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((110592 : ℚ) / 55913) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0007
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (7 : ℚ) * (D : ℚ) * ((((663552 : ℚ) / 391391) : ℚ) - w20Fprod ({3, 11, 13, 17, 23} : Finset ℕ) (w20Kappa 7 ({3, 23} : Finset ℕ))) ≤
            (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (7 : ℚ) * (D : ℚ) * ((((663552 : ℚ) / 391391) : ℚ) - w20Fprod ({3, 11, 13, 17, 23} : Finset ℕ) (w20Kappa 7 ({3, 23} : Finset ℕ))) ≤
              (7 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => 7 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((7 : ℚ) * ((((663552 : ℚ) / 391391) : ℚ) - w20Fprod ({3, 11, 13, 17, 23} : Finset ℕ) (w20Kappa 7 ({3, 23} : Finset ℕ)))) =
            (7 : ℚ) * (D : ℚ) * ((((663552 : ℚ) / 391391) : ℚ) - w20Fprod ({3, 11, 13, 17, 23} : Finset ℕ) (w20Kappa 7 ({3, 23} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((110592 : ℝ) / 55913) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((110592 : ℚ) / 55913) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((110592 : ℝ) / 55913))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((110592 : ℝ) / 55913)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((110592 : ℝ) / 55913)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((110592 : ℚ) / 55913) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have hsuppE2 : (w8Cofactor D 11).primeFactors = (insert 23 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 11 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 11).primeFactors = ({3, 7, 13, 17, 23} : Finset ℕ) := by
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
      have hexpMq : ∀ r : ℕ, (M * 23).factorization r = M.factorization r + (if 23 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (23 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 23 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (11 ^ (D.factorization 11 + 1) * (w8Cofactor D 11)).factorization r ≤
          (M * 23).factorization r := by
        intro r
        have hexp1 : ((11 ^ (D.factorization 11 + 1)) * (w8Cofactor D 11)).factorization r =
            (11 ^ (D.factorization 11 + 1)).factorization r + (w8Cofactor D 11).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (11 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 11
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 11, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (23 : ℕ) = 11 by norm_num), add_zero]
          have hDeq2 := hexpD 11 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 23 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 11 + 1), (1 / (11 : ℚ)) ^ k) *
          I (w8Cofactor D 11) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 11 ∈ insert 23 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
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
      have htE : (((1105920 : ℚ) / 615043) : ℚ) ≤ I (w8Cofactor D 11) := by
        have hle : (((110592 : ℚ) / 55913) : ℚ) ≤ (((11 : ℚ) / 10) : ℚ) * I (w8Cofactor D 11) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((1105920 : ℚ) / 615043) : ℚ) = (((110592 : ℚ) / 55913) : ℚ) / (((11 : ℚ) / 10) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((11 : ℚ) / 10) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 11) (N := M * 23) (D := D) (E := w8Cofactor D 11)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 11) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 11).primeFactors, ∀ e ∈ (w8Cofactor D 11).divisors, e < 11 →
          e.factorization p ≤ w20Kappa 11 ({3, 23} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 11 ({3, 23} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 11).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 11 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 7 ≤ w20Kappa 11 ({3, 23} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 11 ({3, 23} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 11 ({3, 23} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 23 ≤ w20Kappa 11 ({3, 23} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 23 ≤ (w8Cofactor D 11).factorization 23 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 23
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (23 : ℕ) ≠ 11 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => e < 11), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13, 17, 23} : Finset ℕ) (w20Kappa 11 ({3, 23} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 11) (c := 11) (C := ({3, 23} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((1105920 : ℚ) / 615043) : ℚ) - w20Fprod ({3, 7, 13, 17, 23} : Finset ℕ) (w20Kappa 11 ({3, 23} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => 11 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 11
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((110592 : ℚ) / 55913) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0008
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (11 : ℚ) * (D : ℚ) * ((((1105920 : ℚ) / 615043) : ℚ) - w20Fprod ({3, 7, 13, 17, 23} : Finset ℕ) (w20Kappa 11 ({3, 23} : Finset ℕ))) ≤
            (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (11 : ℚ) * (D : ℚ) * ((((1105920 : ℚ) / 615043) : ℚ) - w20Fprod ({3, 7, 13, 17, 23} : Finset ℕ) (w20Kappa 11 ({3, 23} : Finset ℕ))) ≤
              (11 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => 11 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((11 : ℚ) * ((((1105920 : ℚ) / 615043) : ℚ) - w20Fprod ({3, 7, 13, 17, 23} : Finset ℕ) (w20Kappa 11 ({3, 23} : Finset ℕ)))) =
            (11 : ℚ) * (D : ℚ) * ((((1105920 : ℚ) / 615043) : ℚ) - w20Fprod ({3, 7, 13, 17, 23} : Finset ℕ) (w20Kappa 11 ({3, 23} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((110592 : ℝ) / 55913) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((110592 : ℚ) / 55913) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((110592 : ℝ) / 55913))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((110592 : ℝ) / 55913)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((110592 : ℝ) / 55913)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((110592 : ℚ) / 55913) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have hsuppE2 : (w8Cofactor D 13).primeFactors = (insert 23 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 13 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 13).primeFactors = ({3, 7, 11, 17, 23} : Finset ℕ) := by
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
      have hexpMq : ∀ r : ℕ, (M * 23).factorization r = M.factorization r + (if 23 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (23 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 23 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (13 ^ (D.factorization 13 + 1) * (w8Cofactor D 13)).factorization r ≤
          (M * 23).factorization r := by
        intro r
        have hexp1 : ((13 ^ (D.factorization 13 + 1)) * (w8Cofactor D 13)).factorization r =
            (13 ^ (D.factorization 13 + 1)).factorization r + (w8Cofactor D 13).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (13 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 13
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 13, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (23 : ℕ) = 13 by norm_num), add_zero]
          have hDeq2 := hexpD 13 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 23 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 13 + 1), (1 / (13 : ℚ)) ^ k) *
          I (w8Cofactor D 13) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 13 ∈ insert 23 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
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
      have htE : (((1327104 : ℚ) / 726869) : ℚ) ≤ I (w8Cofactor D 13) := by
        have hle : (((110592 : ℚ) / 55913) : ℚ) ≤ (((13 : ℚ) / 12) : ℚ) * I (w8Cofactor D 13) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((1327104 : ℚ) / 726869) : ℚ) = (((110592 : ℚ) / 55913) : ℚ) / (((13 : ℚ) / 12) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((13 : ℚ) / 12) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 13) (N := M * 23) (D := D) (E := w8Cofactor D 13)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 13) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 13).primeFactors, ∀ e ∈ (w8Cofactor D 13).divisors, e < 13 →
          e.factorization p ≤ w20Kappa 13 ({3, 23} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 13 ({3, 23} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 13).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 13 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 7 ≤ w20Kappa 13 ({3, 23} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 13 ({3, 23} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 13 ({3, 23} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 23 ≤ w20Kappa 13 ({3, 23} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 23 ≤ (w8Cofactor D 13).factorization 23 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 23
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (23 : ℕ) ≠ 13 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => e < 13), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 11, 17, 23} : Finset ℕ) (w20Kappa 13 ({3, 23} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 13) (c := 13) (C := ({3, 23} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((1327104 : ℚ) / 726869) : ℚ) - w20Fprod ({3, 7, 11, 17, 23} : Finset ℕ) (w20Kappa 13 ({3, 23} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => 13 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 13
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((110592 : ℚ) / 55913) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0009
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (13 : ℚ) * (D : ℚ) * ((((1327104 : ℚ) / 726869) : ℚ) - w20Fprod ({3, 7, 11, 17, 23} : Finset ℕ) (w20Kappa 13 ({3, 23} : Finset ℕ))) ≤
            (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (13 : ℚ) * (D : ℚ) * ((((1327104 : ℚ) / 726869) : ℚ) - w20Fprod ({3, 7, 11, 17, 23} : Finset ℕ) (w20Kappa 13 ({3, 23} : Finset ℕ))) ≤
              (13 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => 13 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((13 : ℚ) * ((((1327104 : ℚ) / 726869) : ℚ) - w20Fprod ({3, 7, 11, 17, 23} : Finset ℕ) (w20Kappa 13 ({3, 23} : Finset ℕ)))) =
            (13 : ℚ) * (D : ℚ) * ((((1327104 : ℚ) / 726869) : ℚ) - w20Fprod ({3, 7, 11, 17, 23} : Finset ℕ) (w20Kappa 13 ({3, 23} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((110592 : ℝ) / 55913) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((110592 : ℚ) / 55913) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((110592 : ℝ) / 55913))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((110592 : ℝ) / 55913)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((110592 : ℝ) / 55913)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((110592 : ℚ) / 55913) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have hsuppE2 : (w8Cofactor D 17).primeFactors = (insert 23 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 17 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 17).primeFactors = ({3, 7, 11, 13, 23} : Finset ℕ) := by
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
      have hexpMq : ∀ r : ℕ, (M * 23).factorization r = M.factorization r + (if 23 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (23 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 23 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (17 ^ (D.factorization 17 + 1) * (w8Cofactor D 17)).factorization r ≤
          (M * 23).factorization r := by
        intro r
        have hexp1 : ((17 ^ (D.factorization 17 + 1)) * (w8Cofactor D 17)).factorization r =
            (17 ^ (D.factorization 17 + 1)).factorization r + (w8Cofactor D 17).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (17 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 17
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 17, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (23 : ℕ) = 17 by norm_num), add_zero]
          have hDeq2 := hexpD 17 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 23 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 17 + 1), (1 / (17 : ℚ)) ^ k) *
          I (w8Cofactor D 17) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 17 ∈ insert 23 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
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
      have htE : (((1769472 : ℚ) / 950521) : ℚ) ≤ I (w8Cofactor D 17) := by
        have hle : (((110592 : ℚ) / 55913) : ℚ) ≤ (((17 : ℚ) / 16) : ℚ) * I (w8Cofactor D 17) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((1769472 : ℚ) / 950521) : ℚ) = (((110592 : ℚ) / 55913) : ℚ) / (((17 : ℚ) / 16) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((17 : ℚ) / 16) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 17) (N := M * 23) (D := D) (E := w8Cofactor D 17)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 17) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 17).primeFactors, ∀ e ∈ (w8Cofactor D 17).divisors, e < 17 →
          e.factorization p ≤ w20Kappa 17 ({3, 23} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 17 ({3, 23} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 17).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 17 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 7 ≤ w20Kappa 17 ({3, 23} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 17 ({3, 23} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 17 ({3, 23} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 23 ≤ w20Kappa 17 ({3, 23} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 23 ≤ (w8Cofactor D 17).factorization 23 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 23
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (23 : ℕ) ≠ 17 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => e < 17), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 11, 13, 23} : Finset ℕ) (w20Kappa 17 ({3, 23} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 17) (c := 17) (C := ({3, 23} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((1769472 : ℚ) / 950521) : ℚ) - w20Fprod ({3, 7, 11, 13, 23} : Finset ℕ) (w20Kappa 17 ({3, 23} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => 17 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 17
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((110592 : ℚ) / 55913) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0010
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (17 : ℚ) * (D : ℚ) * ((((1769472 : ℚ) / 950521) : ℚ) - w20Fprod ({3, 7, 11, 13, 23} : Finset ℕ) (w20Kappa 17 ({3, 23} : Finset ℕ))) ≤
            (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (17 : ℚ) * (D : ℚ) * ((((1769472 : ℚ) / 950521) : ℚ) - w20Fprod ({3, 7, 11, 13, 23} : Finset ℕ) (w20Kappa 17 ({3, 23} : Finset ℕ))) ≤
              (17 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => 17 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((17 : ℚ) * ((((1769472 : ℚ) / 950521) : ℚ) - w20Fprod ({3, 7, 11, 13, 23} : Finset ℕ) (w20Kappa 17 ({3, 23} : Finset ℕ)))) =
            (17 : ℚ) * (D : ℚ) * ((((1769472 : ℚ) / 950521) : ℚ) - w20Fprod ({3, 7, 11, 13, 23} : Finset ℕ) (w20Kappa 17 ({3, 23} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((110592 : ℝ) / 55913) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((110592 : ℚ) / 55913) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((110592 : ℝ) / 55913))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((110592 : ℝ) / 55913)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((110592 : ℝ) / 55913)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((110592 : ℚ) / 55913) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]




open Finset

set_option maxHeartbeats 6400000 in
theorem w20gapA_qd_PV_b1_q29 {M q D D' : ℕ} (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDmem : D ∈ (M * q).properDivisors) (hgt : 100000000 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({3, 7, 11, 13, 17} : Finset ℕ)) (hqmem : q ∈ w12QsA)
    (hb3 : D.factorization 3 ≤ 1) (hqeq : q = 29) :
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
  · have htD : (((138240 : ℚ) / 70499) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 29 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 29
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
      have heval : (∏ p ∈ insert 29 ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 29 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((138240 : ℚ) / 70499) := by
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
      have hsuppE2 : (w8Cofactor D 3).primeFactors = (insert 29 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 3 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 3).primeFactors = ({7, 11, 13, 17, 29} : Finset ℕ) := by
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
      have hexpMq : ∀ r : ℕ, (M * 29).factorization r = M.factorization r + (if 29 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (29 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 29 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (3 ^ (D.factorization 3 + 1) * (w8Cofactor D 3)).factorization r ≤
          (M * 29).factorization r := by
        intro r
        have hexp1 : ((3 ^ (D.factorization 3 + 1)) * (w8Cofactor D 3)).factorization r =
            (3 ^ (D.factorization 3 + 1)).factorization r + (w8Cofactor D 3).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (3 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 3
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 3, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (29 : ℕ) = 3 by norm_num), add_zero]
          have hDeq2 := hexpD 3 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 29 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 3 + 1), (1 / (3 : ℚ)) ^ k) *
          I (w8Cofactor D 3) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 3 ∈ insert 29 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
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
      have htE : (((103680 : ℚ) / 70499) : ℚ) ≤ I (w8Cofactor D 3) := by
        have hle : (((138240 : ℚ) / 70499) : ℚ) ≤ (((4 : ℚ) / 3) : ℚ) * I (w8Cofactor D 3) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((103680 : ℚ) / 70499) : ℚ) = (((138240 : ℚ) / 70499) : ℚ) / (((4 : ℚ) / 3) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((4 : ℚ) / 3) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 3) (N := M * 29) (D := D) (E := w8Cofactor D 3)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 3) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 3).primeFactors, ∀ e ∈ (w8Cofactor D 3).divisors, e < 3 →
          e.factorization p ≤ w20Kappa 3 ({29} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 ({29} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 3 ({29} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 3 ({29} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 3 ({29} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 29 ≤ w20Kappa 3 ({29} : Finset ℕ) 29
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 29 ≤ (w8Cofactor D 3).factorization 29 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 29
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (29 : ℕ) ≠ 3 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => e < 3), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 11, 13, 17, 29} : Finset ℕ) (w20Kappa 3 ({29} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 3) (c := 3) (C := ({29} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((103680 : ℚ) / 70499) : ℚ) - w20Fprod ({7, 11, 13, 17, 29} : Finset ℕ) (w20Kappa 3 ({29} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => 3 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 3
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((138240 : ℚ) / 70499) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0011
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (3 : ℚ) * (D : ℚ) * ((((103680 : ℚ) / 70499) : ℚ) - w20Fprod ({7, 11, 13, 17, 29} : Finset ℕ) (w20Kappa 3 ({29} : Finset ℕ))) ≤
            (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (3 : ℚ) * (D : ℚ) * ((((103680 : ℚ) / 70499) : ℚ) - w20Fprod ({7, 11, 13, 17, 29} : Finset ℕ) (w20Kappa 3 ({29} : Finset ℕ))) ≤
              (3 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => 3 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((3 : ℚ) * ((((103680 : ℚ) / 70499) : ℚ) - w20Fprod ({7, 11, 13, 17, 29} : Finset ℕ) (w20Kappa 3 ({29} : Finset ℕ)))) =
            (3 : ℚ) * (D : ℚ) * ((((103680 : ℚ) / 70499) : ℚ) - w20Fprod ({7, 11, 13, 17, 29} : Finset ℕ) (w20Kappa 3 ({29} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((138240 : ℝ) / 70499) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((138240 : ℚ) / 70499) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((138240 : ℝ) / 70499))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((138240 : ℝ) / 70499)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((138240 : ℝ) / 70499)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((138240 : ℚ) / 70499) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have hsuppE2 : (w8Cofactor D 7).primeFactors = (insert 29 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 7 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 7).primeFactors = ({3, 11, 13, 17, 29} : Finset ℕ) := by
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
      have hexpMq : ∀ r : ℕ, (M * 29).factorization r = M.factorization r + (if 29 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (29 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 29 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (7 ^ (D.factorization 7 + 1) * (w8Cofactor D 7)).factorization r ≤
          (M * 29).factorization r := by
        intro r
        have hexp1 : ((7 ^ (D.factorization 7 + 1)) * (w8Cofactor D 7)).factorization r =
            (7 ^ (D.factorization 7 + 1)).factorization r + (w8Cofactor D 7).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (7 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 7
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 7, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (29 : ℕ) = 7 by norm_num), add_zero]
          have hDeq2 := hexpD 7 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 29 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 7 + 1), (1 / (7 : ℚ)) ^ k) *
          I (w8Cofactor D 7) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 7 ∈ insert 29 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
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
      have htE : (((829440 : ℚ) / 493493) : ℚ) ≤ I (w8Cofactor D 7) := by
        have hle : (((138240 : ℚ) / 70499) : ℚ) ≤ (((7 : ℚ) / 6) : ℚ) * I (w8Cofactor D 7) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((829440 : ℚ) / 493493) : ℚ) = (((138240 : ℚ) / 70499) : ℚ) / (((7 : ℚ) / 6) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((7 : ℚ) / 6) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 7) (N := M * 29) (D := D) (E := w8Cofactor D 7)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 7) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 7).primeFactors, ∀ e ∈ (w8Cofactor D 7).divisors, e < 7 →
          e.factorization p ≤ w20Kappa 7 ({3, 29} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 7 ({3, 29} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 7).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 7 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 7 ({3, 29} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 7 ({3, 29} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 7 ({3, 29} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 29 ≤ w20Kappa 7 ({3, 29} : Finset ℕ) 29
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 29 ≤ (w8Cofactor D 7).factorization 29 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 29
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (29 : ℕ) ≠ 7 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => e < 7), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13, 17, 29} : Finset ℕ) (w20Kappa 7 ({3, 29} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 7) (c := 7) (C := ({3, 29} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((829440 : ℚ) / 493493) : ℚ) - w20Fprod ({3, 11, 13, 17, 29} : Finset ℕ) (w20Kappa 7 ({3, 29} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => 7 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 7
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((138240 : ℚ) / 70499) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0012
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (7 : ℚ) * (D : ℚ) * ((((829440 : ℚ) / 493493) : ℚ) - w20Fprod ({3, 11, 13, 17, 29} : Finset ℕ) (w20Kappa 7 ({3, 29} : Finset ℕ))) ≤
            (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (7 : ℚ) * (D : ℚ) * ((((829440 : ℚ) / 493493) : ℚ) - w20Fprod ({3, 11, 13, 17, 29} : Finset ℕ) (w20Kappa 7 ({3, 29} : Finset ℕ))) ≤
              (7 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => 7 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((7 : ℚ) * ((((829440 : ℚ) / 493493) : ℚ) - w20Fprod ({3, 11, 13, 17, 29} : Finset ℕ) (w20Kappa 7 ({3, 29} : Finset ℕ)))) =
            (7 : ℚ) * (D : ℚ) * ((((829440 : ℚ) / 493493) : ℚ) - w20Fprod ({3, 11, 13, 17, 29} : Finset ℕ) (w20Kappa 7 ({3, 29} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((138240 : ℝ) / 70499) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((138240 : ℚ) / 70499) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((138240 : ℝ) / 70499))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((138240 : ℝ) / 70499)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((138240 : ℝ) / 70499)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((138240 : ℚ) / 70499) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have hsuppE2 : (w8Cofactor D 11).primeFactors = (insert 29 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 11 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 11).primeFactors = ({3, 7, 13, 17, 29} : Finset ℕ) := by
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
      have hexpMq : ∀ r : ℕ, (M * 29).factorization r = M.factorization r + (if 29 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (29 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 29 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (11 ^ (D.factorization 11 + 1) * (w8Cofactor D 11)).factorization r ≤
          (M * 29).factorization r := by
        intro r
        have hexp1 : ((11 ^ (D.factorization 11 + 1)) * (w8Cofactor D 11)).factorization r =
            (11 ^ (D.factorization 11 + 1)).factorization r + (w8Cofactor D 11).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (11 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 11
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 11, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (29 : ℕ) = 11 by norm_num), add_zero]
          have hDeq2 := hexpD 11 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 29 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 11 + 1), (1 / (11 : ℚ)) ^ k) *
          I (w8Cofactor D 11) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 11 ∈ insert 29 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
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
      have htE : (((1382400 : ℚ) / 775489) : ℚ) ≤ I (w8Cofactor D 11) := by
        have hle : (((138240 : ℚ) / 70499) : ℚ) ≤ (((11 : ℚ) / 10) : ℚ) * I (w8Cofactor D 11) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((1382400 : ℚ) / 775489) : ℚ) = (((138240 : ℚ) / 70499) : ℚ) / (((11 : ℚ) / 10) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((11 : ℚ) / 10) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 11) (N := M * 29) (D := D) (E := w8Cofactor D 11)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 11) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 11).primeFactors, ∀ e ∈ (w8Cofactor D 11).divisors, e < 11 →
          e.factorization p ≤ w20Kappa 11 ({3, 29} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 11 ({3, 29} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 11).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 11 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 7 ≤ w20Kappa 11 ({3, 29} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 11 ({3, 29} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 11 ({3, 29} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 29 ≤ w20Kappa 11 ({3, 29} : Finset ℕ) 29
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 29 ≤ (w8Cofactor D 11).factorization 29 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 29
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (29 : ℕ) ≠ 11 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => e < 11), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13, 17, 29} : Finset ℕ) (w20Kappa 11 ({3, 29} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 11) (c := 11) (C := ({3, 29} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((1382400 : ℚ) / 775489) : ℚ) - w20Fprod ({3, 7, 13, 17, 29} : Finset ℕ) (w20Kappa 11 ({3, 29} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => 11 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 11
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((138240 : ℚ) / 70499) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0013
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (11 : ℚ) * (D : ℚ) * ((((1382400 : ℚ) / 775489) : ℚ) - w20Fprod ({3, 7, 13, 17, 29} : Finset ℕ) (w20Kappa 11 ({3, 29} : Finset ℕ))) ≤
            (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (11 : ℚ) * (D : ℚ) * ((((1382400 : ℚ) / 775489) : ℚ) - w20Fprod ({3, 7, 13, 17, 29} : Finset ℕ) (w20Kappa 11 ({3, 29} : Finset ℕ))) ≤
              (11 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => 11 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((11 : ℚ) * ((((1382400 : ℚ) / 775489) : ℚ) - w20Fprod ({3, 7, 13, 17, 29} : Finset ℕ) (w20Kappa 11 ({3, 29} : Finset ℕ)))) =
            (11 : ℚ) * (D : ℚ) * ((((1382400 : ℚ) / 775489) : ℚ) - w20Fprod ({3, 7, 13, 17, 29} : Finset ℕ) (w20Kappa 11 ({3, 29} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((138240 : ℝ) / 70499) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((138240 : ℚ) / 70499) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((138240 : ℝ) / 70499))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((138240 : ℝ) / 70499)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((138240 : ℝ) / 70499)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((138240 : ℚ) / 70499) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have hsuppE2 : (w8Cofactor D 13).primeFactors = (insert 29 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 13 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 13).primeFactors = ({3, 7, 11, 17, 29} : Finset ℕ) := by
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
      have hexpMq : ∀ r : ℕ, (M * 29).factorization r = M.factorization r + (if 29 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (29 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 29 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (13 ^ (D.factorization 13 + 1) * (w8Cofactor D 13)).factorization r ≤
          (M * 29).factorization r := by
        intro r
        have hexp1 : ((13 ^ (D.factorization 13 + 1)) * (w8Cofactor D 13)).factorization r =
            (13 ^ (D.factorization 13 + 1)).factorization r + (w8Cofactor D 13).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (13 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 13
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 13, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (29 : ℕ) = 13 by norm_num), add_zero]
          have hDeq2 := hexpD 13 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 29 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 13 + 1), (1 / (13 : ℚ)) ^ k) *
          I (w8Cofactor D 13) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 13 ∈ insert 29 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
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
      have htE : (((1658880 : ℚ) / 916487) : ℚ) ≤ I (w8Cofactor D 13) := by
        have hle : (((138240 : ℚ) / 70499) : ℚ) ≤ (((13 : ℚ) / 12) : ℚ) * I (w8Cofactor D 13) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((1658880 : ℚ) / 916487) : ℚ) = (((138240 : ℚ) / 70499) : ℚ) / (((13 : ℚ) / 12) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((13 : ℚ) / 12) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 13) (N := M * 29) (D := D) (E := w8Cofactor D 13)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 13) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 13).primeFactors, ∀ e ∈ (w8Cofactor D 13).divisors, e < 13 →
          e.factorization p ≤ w20Kappa 13 ({3, 29} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 13 ({3, 29} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 13).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 13 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 7 ≤ w20Kappa 13 ({3, 29} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 13 ({3, 29} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 13 ({3, 29} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 29 ≤ w20Kappa 13 ({3, 29} : Finset ℕ) 29
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 29 ≤ (w8Cofactor D 13).factorization 29 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 29
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (29 : ℕ) ≠ 13 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => e < 13), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 11, 17, 29} : Finset ℕ) (w20Kappa 13 ({3, 29} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 13) (c := 13) (C := ({3, 29} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((1658880 : ℚ) / 916487) : ℚ) - w20Fprod ({3, 7, 11, 17, 29} : Finset ℕ) (w20Kappa 13 ({3, 29} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => 13 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 13
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((138240 : ℚ) / 70499) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0014
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (13 : ℚ) * (D : ℚ) * ((((1658880 : ℚ) / 916487) : ℚ) - w20Fprod ({3, 7, 11, 17, 29} : Finset ℕ) (w20Kappa 13 ({3, 29} : Finset ℕ))) ≤
            (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (13 : ℚ) * (D : ℚ) * ((((1658880 : ℚ) / 916487) : ℚ) - w20Fprod ({3, 7, 11, 17, 29} : Finset ℕ) (w20Kappa 13 ({3, 29} : Finset ℕ))) ≤
              (13 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => 13 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((13 : ℚ) * ((((1658880 : ℚ) / 916487) : ℚ) - w20Fprod ({3, 7, 11, 17, 29} : Finset ℕ) (w20Kappa 13 ({3, 29} : Finset ℕ)))) =
            (13 : ℚ) * (D : ℚ) * ((((1658880 : ℚ) / 916487) : ℚ) - w20Fprod ({3, 7, 11, 17, 29} : Finset ℕ) (w20Kappa 13 ({3, 29} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((138240 : ℝ) / 70499) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((138240 : ℚ) / 70499) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((138240 : ℝ) / 70499))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((138240 : ℝ) / 70499)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((138240 : ℝ) / 70499)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((138240 : ℚ) / 70499) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have hsuppE2 : (w8Cofactor D 17).primeFactors = (insert 29 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 17 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 17).primeFactors = ({3, 7, 11, 13, 29} : Finset ℕ) := by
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
      have hexpMq : ∀ r : ℕ, (M * 29).factorization r = M.factorization r + (if 29 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (29 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 29 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (17 ^ (D.factorization 17 + 1) * (w8Cofactor D 17)).factorization r ≤
          (M * 29).factorization r := by
        intro r
        have hexp1 : ((17 ^ (D.factorization 17 + 1)) * (w8Cofactor D 17)).factorization r =
            (17 ^ (D.factorization 17 + 1)).factorization r + (w8Cofactor D 17).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (17 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 17
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 17, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (29 : ℕ) = 17 by norm_num), add_zero]
          have hDeq2 := hexpD 17 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 29 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 17 + 1), (1 / (17 : ℚ)) ^ k) *
          I (w8Cofactor D 17) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 17 ∈ insert 29 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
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
      have htE : (((2211840 : ℚ) / 1198483) : ℚ) ≤ I (w8Cofactor D 17) := by
        have hle : (((138240 : ℚ) / 70499) : ℚ) ≤ (((17 : ℚ) / 16) : ℚ) * I (w8Cofactor D 17) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((2211840 : ℚ) / 1198483) : ℚ) = (((138240 : ℚ) / 70499) : ℚ) / (((17 : ℚ) / 16) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((17 : ℚ) / 16) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 17) (N := M * 29) (D := D) (E := w8Cofactor D 17)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 17) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 17).primeFactors, ∀ e ∈ (w8Cofactor D 17).divisors, e < 17 →
          e.factorization p ≤ w20Kappa 17 ({3, 29} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 17 ({3, 29} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 17).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 17 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 7 ≤ w20Kappa 17 ({3, 29} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 17 ({3, 29} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 17 ({3, 29} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 29 ≤ w20Kappa 17 ({3, 29} : Finset ℕ) 29
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 29 ≤ (w8Cofactor D 17).factorization 29 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 29
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (29 : ℕ) ≠ 17 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => e < 17), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 11, 13, 29} : Finset ℕ) (w20Kappa 17 ({3, 29} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 17) (c := 17) (C := ({3, 29} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((2211840 : ℚ) / 1198483) : ℚ) - w20Fprod ({3, 7, 11, 13, 29} : Finset ℕ) (w20Kappa 17 ({3, 29} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => 17 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 17
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((138240 : ℚ) / 70499) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0015
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (17 : ℚ) * (D : ℚ) * ((((2211840 : ℚ) / 1198483) : ℚ) - w20Fprod ({3, 7, 11, 13, 29} : Finset ℕ) (w20Kappa 17 ({3, 29} : Finset ℕ))) ≤
            (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (17 : ℚ) * (D : ℚ) * ((((2211840 : ℚ) / 1198483) : ℚ) - w20Fprod ({3, 7, 11, 13, 29} : Finset ℕ) (w20Kappa 17 ({3, 29} : Finset ℕ))) ≤
              (17 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => 17 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((17 : ℚ) * ((((2211840 : ℚ) / 1198483) : ℚ) - w20Fprod ({3, 7, 11, 13, 29} : Finset ℕ) (w20Kappa 17 ({3, 29} : Finset ℕ)))) =
            (17 : ℚ) * (D : ℚ) * ((((2211840 : ℚ) / 1198483) : ℚ) - w20Fprod ({3, 7, 11, 13, 29} : Finset ℕ) (w20Kappa 17 ({3, 29} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((138240 : ℝ) / 70499) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((138240 : ℚ) / 70499) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((138240 : ℝ) / 70499))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((138240 : ℝ) / 70499)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((138240 : ℝ) / 70499)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((138240 : ℚ) / 70499) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]




open Finset

set_option maxHeartbeats 6400000 in
theorem w20gapA_qd_PV_b1_q31 {M q D D' : ℕ} (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDmem : D ∈ (M * q).properDivisors) (hgt : 100000000 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({3, 7, 11, 13, 17} : Finset ℕ)) (hqmem : q ∈ w12QsA)
    (hb3 : D.factorization 3 ≤ 1) (hqeq : q = 31) :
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
  · have htD : (((147456 : ℚ) / 75361) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 31 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 31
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
      have heval : (∏ p ∈ insert 31 ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 31 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((147456 : ℚ) / 75361) := by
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
      have hsuppE2 : (w8Cofactor D 3).primeFactors = (insert 31 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 3 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 3).primeFactors = ({7, 11, 13, 17, 31} : Finset ℕ) := by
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
      have hexpMq : ∀ r : ℕ, (M * 31).factorization r = M.factorization r + (if 31 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (31 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 31 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (3 ^ (D.factorization 3 + 1) * (w8Cofactor D 3)).factorization r ≤
          (M * 31).factorization r := by
        intro r
        have hexp1 : ((3 ^ (D.factorization 3 + 1)) * (w8Cofactor D 3)).factorization r =
            (3 ^ (D.factorization 3 + 1)).factorization r + (w8Cofactor D 3).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (3 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 3
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 3, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (31 : ℕ) = 3 by norm_num), add_zero]
          have hDeq2 := hexpD 3 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 31 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 3 + 1), (1 / (3 : ℚ)) ^ k) *
          I (w8Cofactor D 3) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 3 ∈ insert 31 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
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
      have htE : (((110592 : ℚ) / 75361) : ℚ) ≤ I (w8Cofactor D 3) := by
        have hle : (((147456 : ℚ) / 75361) : ℚ) ≤ (((4 : ℚ) / 3) : ℚ) * I (w8Cofactor D 3) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((110592 : ℚ) / 75361) : ℚ) = (((147456 : ℚ) / 75361) : ℚ) / (((4 : ℚ) / 3) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((4 : ℚ) / 3) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 3) (N := M * 31) (D := D) (E := w8Cofactor D 3)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 3) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 3).primeFactors, ∀ e ∈ (w8Cofactor D 3).divisors, e < 3 →
          e.factorization p ≤ w20Kappa 3 ({31} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 ({31} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 3 ({31} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 3 ({31} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 3 ({31} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 31 ≤ w20Kappa 3 ({31} : Finset ℕ) 31
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 31 ≤ (w8Cofactor D 3).factorization 31 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 31
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (31 : ℕ) ≠ 3 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => e < 3), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 11, 13, 17, 31} : Finset ℕ) (w20Kappa 3 ({31} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 3) (c := 3) (C := ({31} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((110592 : ℚ) / 75361) : ℚ) - w20Fprod ({7, 11, 13, 17, 31} : Finset ℕ) (w20Kappa 3 ({31} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => 3 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 3
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((147456 : ℚ) / 75361) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0016
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (3 : ℚ) * (D : ℚ) * ((((110592 : ℚ) / 75361) : ℚ) - w20Fprod ({7, 11, 13, 17, 31} : Finset ℕ) (w20Kappa 3 ({31} : Finset ℕ))) ≤
            (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (3 : ℚ) * (D : ℚ) * ((((110592 : ℚ) / 75361) : ℚ) - w20Fprod ({7, 11, 13, 17, 31} : Finset ℕ) (w20Kappa 3 ({31} : Finset ℕ))) ≤
              (3 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => 3 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((3 : ℚ) * ((((110592 : ℚ) / 75361) : ℚ) - w20Fprod ({7, 11, 13, 17, 31} : Finset ℕ) (w20Kappa 3 ({31} : Finset ℕ)))) =
            (3 : ℚ) * (D : ℚ) * ((((110592 : ℚ) / 75361) : ℚ) - w20Fprod ({7, 11, 13, 17, 31} : Finset ℕ) (w20Kappa 3 ({31} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((147456 : ℝ) / 75361) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((147456 : ℚ) / 75361) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((147456 : ℝ) / 75361))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((147456 : ℝ) / 75361)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((147456 : ℝ) / 75361)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((147456 : ℚ) / 75361) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have hsuppE2 : (w8Cofactor D 7).primeFactors = (insert 31 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 7 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 7).primeFactors = ({3, 11, 13, 17, 31} : Finset ℕ) := by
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
      have hexpMq : ∀ r : ℕ, (M * 31).factorization r = M.factorization r + (if 31 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (31 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 31 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (7 ^ (D.factorization 7 + 1) * (w8Cofactor D 7)).factorization r ≤
          (M * 31).factorization r := by
        intro r
        have hexp1 : ((7 ^ (D.factorization 7 + 1)) * (w8Cofactor D 7)).factorization r =
            (7 ^ (D.factorization 7 + 1)).factorization r + (w8Cofactor D 7).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (7 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 7
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 7, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (31 : ℕ) = 7 by norm_num), add_zero]
          have hDeq2 := hexpD 7 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 31 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 7 + 1), (1 / (7 : ℚ)) ^ k) *
          I (w8Cofactor D 7) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 7 ∈ insert 31 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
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
      have htE : (((884736 : ℚ) / 527527) : ℚ) ≤ I (w8Cofactor D 7) := by
        have hle : (((147456 : ℚ) / 75361) : ℚ) ≤ (((7 : ℚ) / 6) : ℚ) * I (w8Cofactor D 7) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((884736 : ℚ) / 527527) : ℚ) = (((147456 : ℚ) / 75361) : ℚ) / (((7 : ℚ) / 6) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((7 : ℚ) / 6) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 7) (N := M * 31) (D := D) (E := w8Cofactor D 7)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 7) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 7).primeFactors, ∀ e ∈ (w8Cofactor D 7).divisors, e < 7 →
          e.factorization p ≤ w20Kappa 7 ({3, 31} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 7 ({3, 31} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 7).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 7 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 7 ({3, 31} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 7 ({3, 31} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 7 ({3, 31} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 31 ≤ w20Kappa 7 ({3, 31} : Finset ℕ) 31
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 31 ≤ (w8Cofactor D 7).factorization 31 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 31
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (31 : ℕ) ≠ 7 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => e < 7), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13, 17, 31} : Finset ℕ) (w20Kappa 7 ({3, 31} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 7) (c := 7) (C := ({3, 31} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((884736 : ℚ) / 527527) : ℚ) - w20Fprod ({3, 11, 13, 17, 31} : Finset ℕ) (w20Kappa 7 ({3, 31} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => 7 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 7
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((147456 : ℚ) / 75361) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0017
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (7 : ℚ) * (D : ℚ) * ((((884736 : ℚ) / 527527) : ℚ) - w20Fprod ({3, 11, 13, 17, 31} : Finset ℕ) (w20Kappa 7 ({3, 31} : Finset ℕ))) ≤
            (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (7 : ℚ) * (D : ℚ) * ((((884736 : ℚ) / 527527) : ℚ) - w20Fprod ({3, 11, 13, 17, 31} : Finset ℕ) (w20Kappa 7 ({3, 31} : Finset ℕ))) ≤
              (7 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => 7 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((7 : ℚ) * ((((884736 : ℚ) / 527527) : ℚ) - w20Fprod ({3, 11, 13, 17, 31} : Finset ℕ) (w20Kappa 7 ({3, 31} : Finset ℕ)))) =
            (7 : ℚ) * (D : ℚ) * ((((884736 : ℚ) / 527527) : ℚ) - w20Fprod ({3, 11, 13, 17, 31} : Finset ℕ) (w20Kappa 7 ({3, 31} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((147456 : ℝ) / 75361) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((147456 : ℚ) / 75361) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((147456 : ℝ) / 75361))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((147456 : ℝ) / 75361)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((147456 : ℝ) / 75361)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((147456 : ℚ) / 75361) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have hsuppE2 : (w8Cofactor D 11).primeFactors = (insert 31 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 11 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 11).primeFactors = ({3, 7, 13, 17, 31} : Finset ℕ) := by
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
      have hexpMq : ∀ r : ℕ, (M * 31).factorization r = M.factorization r + (if 31 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (31 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 31 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (11 ^ (D.factorization 11 + 1) * (w8Cofactor D 11)).factorization r ≤
          (M * 31).factorization r := by
        intro r
        have hexp1 : ((11 ^ (D.factorization 11 + 1)) * (w8Cofactor D 11)).factorization r =
            (11 ^ (D.factorization 11 + 1)).factorization r + (w8Cofactor D 11).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (11 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 11
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 11, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (31 : ℕ) = 11 by norm_num), add_zero]
          have hDeq2 := hexpD 11 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 31 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 11 + 1), (1 / (11 : ℚ)) ^ k) *
          I (w8Cofactor D 11) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 11 ∈ insert 31 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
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
      have htE : (((1474560 : ℚ) / 828971) : ℚ) ≤ I (w8Cofactor D 11) := by
        have hle : (((147456 : ℚ) / 75361) : ℚ) ≤ (((11 : ℚ) / 10) : ℚ) * I (w8Cofactor D 11) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((1474560 : ℚ) / 828971) : ℚ) = (((147456 : ℚ) / 75361) : ℚ) / (((11 : ℚ) / 10) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((11 : ℚ) / 10) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 11) (N := M * 31) (D := D) (E := w8Cofactor D 11)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 11) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 11).primeFactors, ∀ e ∈ (w8Cofactor D 11).divisors, e < 11 →
          e.factorization p ≤ w20Kappa 11 ({3, 31} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 11 ({3, 31} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 11).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 11 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 7 ≤ w20Kappa 11 ({3, 31} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 11 ({3, 31} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 11 ({3, 31} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 31 ≤ w20Kappa 11 ({3, 31} : Finset ℕ) 31
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 31 ≤ (w8Cofactor D 11).factorization 31 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 31
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (31 : ℕ) ≠ 11 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => e < 11), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13, 17, 31} : Finset ℕ) (w20Kappa 11 ({3, 31} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 11) (c := 11) (C := ({3, 31} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((1474560 : ℚ) / 828971) : ℚ) - w20Fprod ({3, 7, 13, 17, 31} : Finset ℕ) (w20Kappa 11 ({3, 31} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => 11 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 11
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((147456 : ℚ) / 75361) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0018
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (11 : ℚ) * (D : ℚ) * ((((1474560 : ℚ) / 828971) : ℚ) - w20Fprod ({3, 7, 13, 17, 31} : Finset ℕ) (w20Kappa 11 ({3, 31} : Finset ℕ))) ≤
            (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (11 : ℚ) * (D : ℚ) * ((((1474560 : ℚ) / 828971) : ℚ) - w20Fprod ({3, 7, 13, 17, 31} : Finset ℕ) (w20Kappa 11 ({3, 31} : Finset ℕ))) ≤
              (11 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => 11 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((11 : ℚ) * ((((1474560 : ℚ) / 828971) : ℚ) - w20Fprod ({3, 7, 13, 17, 31} : Finset ℕ) (w20Kappa 11 ({3, 31} : Finset ℕ)))) =
            (11 : ℚ) * (D : ℚ) * ((((1474560 : ℚ) / 828971) : ℚ) - w20Fprod ({3, 7, 13, 17, 31} : Finset ℕ) (w20Kappa 11 ({3, 31} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((147456 : ℝ) / 75361) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((147456 : ℚ) / 75361) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((147456 : ℝ) / 75361))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((147456 : ℝ) / 75361)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((147456 : ℝ) / 75361)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((147456 : ℚ) / 75361) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have hsuppE2 : (w8Cofactor D 13).primeFactors = (insert 31 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 13 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 13).primeFactors = ({3, 7, 11, 17, 31} : Finset ℕ) := by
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
      have hexpMq : ∀ r : ℕ, (M * 31).factorization r = M.factorization r + (if 31 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (31 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 31 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (13 ^ (D.factorization 13 + 1) * (w8Cofactor D 13)).factorization r ≤
          (M * 31).factorization r := by
        intro r
        have hexp1 : ((13 ^ (D.factorization 13 + 1)) * (w8Cofactor D 13)).factorization r =
            (13 ^ (D.factorization 13 + 1)).factorization r + (w8Cofactor D 13).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (13 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 13
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 13, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (31 : ℕ) = 13 by norm_num), add_zero]
          have hDeq2 := hexpD 13 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 31 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 13 + 1), (1 / (13 : ℚ)) ^ k) *
          I (w8Cofactor D 13) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 13 ∈ insert 31 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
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
      have htE : (((1769472 : ℚ) / 979693) : ℚ) ≤ I (w8Cofactor D 13) := by
        have hle : (((147456 : ℚ) / 75361) : ℚ) ≤ (((13 : ℚ) / 12) : ℚ) * I (w8Cofactor D 13) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((1769472 : ℚ) / 979693) : ℚ) = (((147456 : ℚ) / 75361) : ℚ) / (((13 : ℚ) / 12) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((13 : ℚ) / 12) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 13) (N := M * 31) (D := D) (E := w8Cofactor D 13)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 13) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 13).primeFactors, ∀ e ∈ (w8Cofactor D 13).divisors, e < 13 →
          e.factorization p ≤ w20Kappa 13 ({3, 31} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 13 ({3, 31} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 13).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 13 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 7 ≤ w20Kappa 13 ({3, 31} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 13 ({3, 31} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 13 ({3, 31} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 31 ≤ w20Kappa 13 ({3, 31} : Finset ℕ) 31
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 31 ≤ (w8Cofactor D 13).factorization 31 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 31
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (31 : ℕ) ≠ 13 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => e < 13), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 11, 17, 31} : Finset ℕ) (w20Kappa 13 ({3, 31} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 13) (c := 13) (C := ({3, 31} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((1769472 : ℚ) / 979693) : ℚ) - w20Fprod ({3, 7, 11, 17, 31} : Finset ℕ) (w20Kappa 13 ({3, 31} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => 13 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 13
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((147456 : ℚ) / 75361) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0019
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (13 : ℚ) * (D : ℚ) * ((((1769472 : ℚ) / 979693) : ℚ) - w20Fprod ({3, 7, 11, 17, 31} : Finset ℕ) (w20Kappa 13 ({3, 31} : Finset ℕ))) ≤
            (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (13 : ℚ) * (D : ℚ) * ((((1769472 : ℚ) / 979693) : ℚ) - w20Fprod ({3, 7, 11, 17, 31} : Finset ℕ) (w20Kappa 13 ({3, 31} : Finset ℕ))) ≤
              (13 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => 13 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((13 : ℚ) * ((((1769472 : ℚ) / 979693) : ℚ) - w20Fprod ({3, 7, 11, 17, 31} : Finset ℕ) (w20Kappa 13 ({3, 31} : Finset ℕ)))) =
            (13 : ℚ) * (D : ℚ) * ((((1769472 : ℚ) / 979693) : ℚ) - w20Fprod ({3, 7, 11, 17, 31} : Finset ℕ) (w20Kappa 13 ({3, 31} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((147456 : ℝ) / 75361) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((147456 : ℚ) / 75361) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((147456 : ℝ) / 75361))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((147456 : ℝ) / 75361)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((147456 : ℝ) / 75361)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((147456 : ℚ) / 75361) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have hsuppE2 : (w8Cofactor D 17).primeFactors = (insert 31 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 17 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 17).primeFactors = ({3, 7, 11, 13, 31} : Finset ℕ) := by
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
      have hexpMq : ∀ r : ℕ, (M * 31).factorization r = M.factorization r + (if 31 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (31 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 31 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (17 ^ (D.factorization 17 + 1) * (w8Cofactor D 17)).factorization r ≤
          (M * 31).factorization r := by
        intro r
        have hexp1 : ((17 ^ (D.factorization 17 + 1)) * (w8Cofactor D 17)).factorization r =
            (17 ^ (D.factorization 17 + 1)).factorization r + (w8Cofactor D 17).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (17 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 17
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 17, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (31 : ℕ) = 17 by norm_num), add_zero]
          have hDeq2 := hexpD 17 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 31 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 17 + 1), (1 / (17 : ℚ)) ^ k) *
          I (w8Cofactor D 17) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 17 ∈ insert 31 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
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
      have htE : (((2359296 : ℚ) / 1281137) : ℚ) ≤ I (w8Cofactor D 17) := by
        have hle : (((147456 : ℚ) / 75361) : ℚ) ≤ (((17 : ℚ) / 16) : ℚ) * I (w8Cofactor D 17) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((2359296 : ℚ) / 1281137) : ℚ) = (((147456 : ℚ) / 75361) : ℚ) / (((17 : ℚ) / 16) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((17 : ℚ) / 16) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 17) (N := M * 31) (D := D) (E := w8Cofactor D 17)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 17) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 17).primeFactors, ∀ e ∈ (w8Cofactor D 17).divisors, e < 17 →
          e.factorization p ≤ w20Kappa 17 ({3, 31} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 17 ({3, 31} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 17).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 17 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 7 ≤ w20Kappa 17 ({3, 31} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 17 ({3, 31} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 17 ({3, 31} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 31 ≤ w20Kappa 17 ({3, 31} : Finset ℕ) 31
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 31 ≤ (w8Cofactor D 17).factorization 31 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 31
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (31 : ℕ) ≠ 17 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => e < 17), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 11, 13, 31} : Finset ℕ) (w20Kappa 17 ({3, 31} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 17) (c := 17) (C := ({3, 31} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((2359296 : ℚ) / 1281137) : ℚ) - w20Fprod ({3, 7, 11, 13, 31} : Finset ℕ) (w20Kappa 17 ({3, 31} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => 17 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 17
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((147456 : ℚ) / 75361) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0020
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (17 : ℚ) * (D : ℚ) * ((((2359296 : ℚ) / 1281137) : ℚ) - w20Fprod ({3, 7, 11, 13, 31} : Finset ℕ) (w20Kappa 17 ({3, 31} : Finset ℕ))) ≤
            (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (17 : ℚ) * (D : ℚ) * ((((2359296 : ℚ) / 1281137) : ℚ) - w20Fprod ({3, 7, 11, 13, 31} : Finset ℕ) (w20Kappa 17 ({3, 31} : Finset ℕ))) ≤
              (17 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => 17 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((17 : ℚ) * ((((2359296 : ℚ) / 1281137) : ℚ) - w20Fprod ({3, 7, 11, 13, 31} : Finset ℕ) (w20Kappa 17 ({3, 31} : Finset ℕ)))) =
            (17 : ℚ) * (D : ℚ) * ((((2359296 : ℚ) / 1281137) : ℚ) - w20Fprod ({3, 7, 11, 13, 31} : Finset ℕ) (w20Kappa 17 ({3, 31} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((147456 : ℝ) / 75361) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((147456 : ℚ) / 75361) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((147456 : ℝ) / 75361))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((147456 : ℝ) / 75361)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((147456 : ℝ) / 75361)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((147456 : ℚ) / 75361) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]




open Finset

set_option maxHeartbeats 6400000 in
theorem w20gapA_qd_PV_b1_q37 {M q D D' : ℕ} (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDmem : D ∈ (M * q).properDivisors) (hgt : 100000000 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({3, 7, 11, 13, 17} : Finset ℕ)) (hqmem : q ∈ w12QsA)
    (hb3 : D.factorization 3 ≤ 1) (hqeq : q = 37) :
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
  · have htD : (((175104 : ℚ) / 89947) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 37 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 37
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
      have heval : (∏ p ∈ insert 37 ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 37 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((175104 : ℚ) / 89947) := by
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
      have hsuppE2 : (w8Cofactor D 3).primeFactors = (insert 37 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 3 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 3).primeFactors = ({7, 11, 13, 17, 37} : Finset ℕ) := by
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
      have hexpMq : ∀ r : ℕ, (M * 37).factorization r = M.factorization r + (if 37 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (37 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 37 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (3 ^ (D.factorization 3 + 1) * (w8Cofactor D 3)).factorization r ≤
          (M * 37).factorization r := by
        intro r
        have hexp1 : ((3 ^ (D.factorization 3 + 1)) * (w8Cofactor D 3)).factorization r =
            (3 ^ (D.factorization 3 + 1)).factorization r + (w8Cofactor D 3).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (3 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 3
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 3, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (37 : ℕ) = 3 by norm_num), add_zero]
          have hDeq2 := hexpD 3 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 37 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 3 + 1), (1 / (3 : ℚ)) ^ k) *
          I (w8Cofactor D 3) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 3 ∈ insert 37 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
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
      have htE : (((131328 : ℚ) / 89947) : ℚ) ≤ I (w8Cofactor D 3) := by
        have hle : (((175104 : ℚ) / 89947) : ℚ) ≤ (((4 : ℚ) / 3) : ℚ) * I (w8Cofactor D 3) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((131328 : ℚ) / 89947) : ℚ) = (((175104 : ℚ) / 89947) : ℚ) / (((4 : ℚ) / 3) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((4 : ℚ) / 3) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 3) (N := M * 37) (D := D) (E := w8Cofactor D 3)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 3) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 3).primeFactors, ∀ e ∈ (w8Cofactor D 3).divisors, e < 3 →
          e.factorization p ≤ w20Kappa 3 ({37} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 ({37} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 3 ({37} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 3 ({37} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 3 ({37} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 37 ≤ w20Kappa 3 ({37} : Finset ℕ) 37
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 37 ≤ (w8Cofactor D 3).factorization 37 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 37
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (37 : ℕ) ≠ 3 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => e < 3), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 11, 13, 17, 37} : Finset ℕ) (w20Kappa 3 ({37} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 3) (c := 3) (C := ({37} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((131328 : ℚ) / 89947) : ℚ) - w20Fprod ({7, 11, 13, 17, 37} : Finset ℕ) (w20Kappa 3 ({37} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => 3 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 3
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((175104 : ℚ) / 89947) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0021
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (3 : ℚ) * (D : ℚ) * ((((131328 : ℚ) / 89947) : ℚ) - w20Fprod ({7, 11, 13, 17, 37} : Finset ℕ) (w20Kappa 3 ({37} : Finset ℕ))) ≤
            (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (3 : ℚ) * (D : ℚ) * ((((131328 : ℚ) / 89947) : ℚ) - w20Fprod ({7, 11, 13, 17, 37} : Finset ℕ) (w20Kappa 3 ({37} : Finset ℕ))) ≤
              (3 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => 3 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((3 : ℚ) * ((((131328 : ℚ) / 89947) : ℚ) - w20Fprod ({7, 11, 13, 17, 37} : Finset ℕ) (w20Kappa 3 ({37} : Finset ℕ)))) =
            (3 : ℚ) * (D : ℚ) * ((((131328 : ℚ) / 89947) : ℚ) - w20Fprod ({7, 11, 13, 17, 37} : Finset ℕ) (w20Kappa 3 ({37} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((175104 : ℝ) / 89947) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((175104 : ℚ) / 89947) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((175104 : ℝ) / 89947))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((175104 : ℝ) / 89947)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((175104 : ℝ) / 89947)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((175104 : ℚ) / 89947) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have hsuppE2 : (w8Cofactor D 7).primeFactors = (insert 37 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 7 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 7).primeFactors = ({3, 11, 13, 17, 37} : Finset ℕ) := by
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
      have hexpMq : ∀ r : ℕ, (M * 37).factorization r = M.factorization r + (if 37 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (37 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 37 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (7 ^ (D.factorization 7 + 1) * (w8Cofactor D 7)).factorization r ≤
          (M * 37).factorization r := by
        intro r
        have hexp1 : ((7 ^ (D.factorization 7 + 1)) * (w8Cofactor D 7)).factorization r =
            (7 ^ (D.factorization 7 + 1)).factorization r + (w8Cofactor D 7).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (7 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 7
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 7, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (37 : ℕ) = 7 by norm_num), add_zero]
          have hDeq2 := hexpD 7 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 37 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 7 + 1), (1 / (7 : ℚ)) ^ k) *
          I (w8Cofactor D 7) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 7 ∈ insert 37 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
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
      have htE : (((1050624 : ℚ) / 629629) : ℚ) ≤ I (w8Cofactor D 7) := by
        have hle : (((175104 : ℚ) / 89947) : ℚ) ≤ (((7 : ℚ) / 6) : ℚ) * I (w8Cofactor D 7) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((1050624 : ℚ) / 629629) : ℚ) = (((175104 : ℚ) / 89947) : ℚ) / (((7 : ℚ) / 6) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((7 : ℚ) / 6) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 7) (N := M * 37) (D := D) (E := w8Cofactor D 7)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 7) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 7).primeFactors, ∀ e ∈ (w8Cofactor D 7).divisors, e < 7 →
          e.factorization p ≤ w20Kappa 7 ({3, 37} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 7 ({3, 37} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 7).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 7 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 7 ({3, 37} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 7 ({3, 37} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 7 ({3, 37} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 37 ≤ w20Kappa 7 ({3, 37} : Finset ℕ) 37
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 37 ≤ (w8Cofactor D 7).factorization 37 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 37
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (37 : ℕ) ≠ 7 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => e < 7), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13, 17, 37} : Finset ℕ) (w20Kappa 7 ({3, 37} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 7) (c := 7) (C := ({3, 37} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((1050624 : ℚ) / 629629) : ℚ) - w20Fprod ({3, 11, 13, 17, 37} : Finset ℕ) (w20Kappa 7 ({3, 37} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => 7 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 7
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((175104 : ℚ) / 89947) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0022
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (7 : ℚ) * (D : ℚ) * ((((1050624 : ℚ) / 629629) : ℚ) - w20Fprod ({3, 11, 13, 17, 37} : Finset ℕ) (w20Kappa 7 ({3, 37} : Finset ℕ))) ≤
            (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (7 : ℚ) * (D : ℚ) * ((((1050624 : ℚ) / 629629) : ℚ) - w20Fprod ({3, 11, 13, 17, 37} : Finset ℕ) (w20Kappa 7 ({3, 37} : Finset ℕ))) ≤
              (7 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => 7 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((7 : ℚ) * ((((1050624 : ℚ) / 629629) : ℚ) - w20Fprod ({3, 11, 13, 17, 37} : Finset ℕ) (w20Kappa 7 ({3, 37} : Finset ℕ)))) =
            (7 : ℚ) * (D : ℚ) * ((((1050624 : ℚ) / 629629) : ℚ) - w20Fprod ({3, 11, 13, 17, 37} : Finset ℕ) (w20Kappa 7 ({3, 37} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((175104 : ℝ) / 89947) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((175104 : ℚ) / 89947) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((175104 : ℝ) / 89947))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((175104 : ℝ) / 89947)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((175104 : ℝ) / 89947)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((175104 : ℚ) / 89947) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have hsuppE2 : (w8Cofactor D 11).primeFactors = (insert 37 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 11 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 11).primeFactors = ({3, 7, 13, 17, 37} : Finset ℕ) := by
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
      have hexpMq : ∀ r : ℕ, (M * 37).factorization r = M.factorization r + (if 37 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (37 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 37 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (11 ^ (D.factorization 11 + 1) * (w8Cofactor D 11)).factorization r ≤
          (M * 37).factorization r := by
        intro r
        have hexp1 : ((11 ^ (D.factorization 11 + 1)) * (w8Cofactor D 11)).factorization r =
            (11 ^ (D.factorization 11 + 1)).factorization r + (w8Cofactor D 11).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (11 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 11
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 11, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (37 : ℕ) = 11 by norm_num), add_zero]
          have hDeq2 := hexpD 11 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 37 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 11 + 1), (1 / (11 : ℚ)) ^ k) *
          I (w8Cofactor D 11) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 11 ∈ insert 37 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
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
      have htE : (((1751040 : ℚ) / 989417) : ℚ) ≤ I (w8Cofactor D 11) := by
        have hle : (((175104 : ℚ) / 89947) : ℚ) ≤ (((11 : ℚ) / 10) : ℚ) * I (w8Cofactor D 11) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((1751040 : ℚ) / 989417) : ℚ) = (((175104 : ℚ) / 89947) : ℚ) / (((11 : ℚ) / 10) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((11 : ℚ) / 10) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 11) (N := M * 37) (D := D) (E := w8Cofactor D 11)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 11) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 11).primeFactors, ∀ e ∈ (w8Cofactor D 11).divisors, e < 11 →
          e.factorization p ≤ w20Kappa 11 ({3, 37} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 11 ({3, 37} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 11).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 11 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 7 ≤ w20Kappa 11 ({3, 37} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 11 ({3, 37} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 11 ({3, 37} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 37 ≤ w20Kappa 11 ({3, 37} : Finset ℕ) 37
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 37 ≤ (w8Cofactor D 11).factorization 37 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 37
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (37 : ℕ) ≠ 11 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => e < 11), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13, 17, 37} : Finset ℕ) (w20Kappa 11 ({3, 37} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 11) (c := 11) (C := ({3, 37} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((1751040 : ℚ) / 989417) : ℚ) - w20Fprod ({3, 7, 13, 17, 37} : Finset ℕ) (w20Kappa 11 ({3, 37} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => 11 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 11
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((175104 : ℚ) / 89947) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0023
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (11 : ℚ) * (D : ℚ) * ((((1751040 : ℚ) / 989417) : ℚ) - w20Fprod ({3, 7, 13, 17, 37} : Finset ℕ) (w20Kappa 11 ({3, 37} : Finset ℕ))) ≤
            (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (11 : ℚ) * (D : ℚ) * ((((1751040 : ℚ) / 989417) : ℚ) - w20Fprod ({3, 7, 13, 17, 37} : Finset ℕ) (w20Kappa 11 ({3, 37} : Finset ℕ))) ≤
              (11 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => 11 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((11 : ℚ) * ((((1751040 : ℚ) / 989417) : ℚ) - w20Fprod ({3, 7, 13, 17, 37} : Finset ℕ) (w20Kappa 11 ({3, 37} : Finset ℕ)))) =
            (11 : ℚ) * (D : ℚ) * ((((1751040 : ℚ) / 989417) : ℚ) - w20Fprod ({3, 7, 13, 17, 37} : Finset ℕ) (w20Kappa 11 ({3, 37} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((175104 : ℝ) / 89947) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((175104 : ℚ) / 89947) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((175104 : ℝ) / 89947))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((175104 : ℝ) / 89947)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((175104 : ℝ) / 89947)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((175104 : ℚ) / 89947) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have hsuppE2 : (w8Cofactor D 13).primeFactors = (insert 37 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 13 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 13).primeFactors = ({3, 7, 11, 17, 37} : Finset ℕ) := by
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
      have hexpMq : ∀ r : ℕ, (M * 37).factorization r = M.factorization r + (if 37 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (37 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 37 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (13 ^ (D.factorization 13 + 1) * (w8Cofactor D 13)).factorization r ≤
          (M * 37).factorization r := by
        intro r
        have hexp1 : ((13 ^ (D.factorization 13 + 1)) * (w8Cofactor D 13)).factorization r =
            (13 ^ (D.factorization 13 + 1)).factorization r + (w8Cofactor D 13).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (13 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 13
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 13, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (37 : ℕ) = 13 by norm_num), add_zero]
          have hDeq2 := hexpD 13 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 37 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 13 + 1), (1 / (13 : ℚ)) ^ k) *
          I (w8Cofactor D 13) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 13 ∈ insert 37 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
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
      have htE : (((2101248 : ℚ) / 1169311) : ℚ) ≤ I (w8Cofactor D 13) := by
        have hle : (((175104 : ℚ) / 89947) : ℚ) ≤ (((13 : ℚ) / 12) : ℚ) * I (w8Cofactor D 13) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((2101248 : ℚ) / 1169311) : ℚ) = (((175104 : ℚ) / 89947) : ℚ) / (((13 : ℚ) / 12) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((13 : ℚ) / 12) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 13) (N := M * 37) (D := D) (E := w8Cofactor D 13)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 13) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 13).primeFactors, ∀ e ∈ (w8Cofactor D 13).divisors, e < 13 →
          e.factorization p ≤ w20Kappa 13 ({3, 37} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 13 ({3, 37} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 13).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 13 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 7 ≤ w20Kappa 13 ({3, 37} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 13 ({3, 37} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 13 ({3, 37} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 37 ≤ w20Kappa 13 ({3, 37} : Finset ℕ) 37
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 37 ≤ (w8Cofactor D 13).factorization 37 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 37
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (37 : ℕ) ≠ 13 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => e < 13), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 11, 17, 37} : Finset ℕ) (w20Kappa 13 ({3, 37} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 13) (c := 13) (C := ({3, 37} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((2101248 : ℚ) / 1169311) : ℚ) - w20Fprod ({3, 7, 11, 17, 37} : Finset ℕ) (w20Kappa 13 ({3, 37} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => 13 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 13
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((175104 : ℚ) / 89947) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0024
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (13 : ℚ) * (D : ℚ) * ((((2101248 : ℚ) / 1169311) : ℚ) - w20Fprod ({3, 7, 11, 17, 37} : Finset ℕ) (w20Kappa 13 ({3, 37} : Finset ℕ))) ≤
            (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (13 : ℚ) * (D : ℚ) * ((((2101248 : ℚ) / 1169311) : ℚ) - w20Fprod ({3, 7, 11, 17, 37} : Finset ℕ) (w20Kappa 13 ({3, 37} : Finset ℕ))) ≤
              (13 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => 13 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((13 : ℚ) * ((((2101248 : ℚ) / 1169311) : ℚ) - w20Fprod ({3, 7, 11, 17, 37} : Finset ℕ) (w20Kappa 13 ({3, 37} : Finset ℕ)))) =
            (13 : ℚ) * (D : ℚ) * ((((2101248 : ℚ) / 1169311) : ℚ) - w20Fprod ({3, 7, 11, 17, 37} : Finset ℕ) (w20Kappa 13 ({3, 37} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((175104 : ℝ) / 89947) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((175104 : ℚ) / 89947) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((175104 : ℝ) / 89947))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((175104 : ℝ) / 89947)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((175104 : ℝ) / 89947)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((175104 : ℚ) / 89947) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have hsuppE2 : (w8Cofactor D 17).primeFactors = (insert 37 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 17 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 17).primeFactors = ({3, 7, 11, 13, 37} : Finset ℕ) := by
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
      have hexpMq : ∀ r : ℕ, (M * 37).factorization r = M.factorization r + (if 37 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (37 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 37 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (17 ^ (D.factorization 17 + 1) * (w8Cofactor D 17)).factorization r ≤
          (M * 37).factorization r := by
        intro r
        have hexp1 : ((17 ^ (D.factorization 17 + 1)) * (w8Cofactor D 17)).factorization r =
            (17 ^ (D.factorization 17 + 1)).factorization r + (w8Cofactor D 17).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (17 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 17
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 17, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (37 : ℕ) = 17 by norm_num), add_zero]
          have hDeq2 := hexpD 17 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 37 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 17 + 1), (1 / (17 : ℚ)) ^ k) *
          I (w8Cofactor D 17) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 17 ∈ insert 37 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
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
      have htE : (((2801664 : ℚ) / 1529099) : ℚ) ≤ I (w8Cofactor D 17) := by
        have hle : (((175104 : ℚ) / 89947) : ℚ) ≤ (((17 : ℚ) / 16) : ℚ) * I (w8Cofactor D 17) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((2801664 : ℚ) / 1529099) : ℚ) = (((175104 : ℚ) / 89947) : ℚ) / (((17 : ℚ) / 16) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((17 : ℚ) / 16) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 17) (N := M * 37) (D := D) (E := w8Cofactor D 17)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 17) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 17).primeFactors, ∀ e ∈ (w8Cofactor D 17).divisors, e < 17 →
          e.factorization p ≤ w20Kappa 17 ({3, 37} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 17 ({3, 37} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 17).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 17 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 7 ≤ w20Kappa 17 ({3, 37} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 17 ({3, 37} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 17 ({3, 37} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 37 ≤ w20Kappa 17 ({3, 37} : Finset ℕ) 37
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 37 ≤ (w8Cofactor D 17).factorization 37 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 37
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (37 : ℕ) ≠ 17 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => e < 17), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 11, 13, 37} : Finset ℕ) (w20Kappa 17 ({3, 37} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 17) (c := 17) (C := ({3, 37} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((2801664 : ℚ) / 1529099) : ℚ) - w20Fprod ({3, 7, 11, 13, 37} : Finset ℕ) (w20Kappa 17 ({3, 37} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => 17 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 17
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((175104 : ℚ) / 89947) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0025
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (17 : ℚ) * (D : ℚ) * ((((2801664 : ℚ) / 1529099) : ℚ) - w20Fprod ({3, 7, 11, 13, 37} : Finset ℕ) (w20Kappa 17 ({3, 37} : Finset ℕ))) ≤
            (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (17 : ℚ) * (D : ℚ) * ((((2801664 : ℚ) / 1529099) : ℚ) - w20Fprod ({3, 7, 11, 13, 37} : Finset ℕ) (w20Kappa 17 ({3, 37} : Finset ℕ))) ≤
              (17 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => 17 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((17 : ℚ) * ((((2801664 : ℚ) / 1529099) : ℚ) - w20Fprod ({3, 7, 11, 13, 37} : Finset ℕ) (w20Kappa 17 ({3, 37} : Finset ℕ)))) =
            (17 : ℚ) * (D : ℚ) * ((((2801664 : ℚ) / 1529099) : ℚ) - w20Fprod ({3, 7, 11, 13, 37} : Finset ℕ) (w20Kappa 17 ({3, 37} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((175104 : ℝ) / 89947) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((175104 : ℚ) / 89947) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((175104 : ℝ) / 89947))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((175104 : ℝ) / 89947)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((175104 : ℝ) / 89947)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((175104 : ℚ) / 89947) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]




open Finset

set_option maxHeartbeats 6400000 in
theorem w20gapA_qd_PV_b1_q41 {M q D D' : ℕ} (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDmem : D ∈ (M * q).properDivisors) (hgt : 100000000 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({3, 7, 11, 13, 17} : Finset ℕ)) (hqmem : q ∈ w12QsA)
    (hb3 : D.factorization 3 ≤ 1) (hqeq : q = 41) :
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
  · have htD : (((193536 : ℚ) / 99671) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 41 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 41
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
      have heval : (∏ p ∈ insert 41 ({3, 7, 11, 13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 41 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 1))))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((193536 : ℚ) / 99671) := by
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
      have hsuppE2 : (w8Cofactor D 3).primeFactors = (insert 41 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 3 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 3).primeFactors = ({7, 11, 13, 17, 41} : Finset ℕ) := by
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
      have hexpMq : ∀ r : ℕ, (M * 41).factorization r = M.factorization r + (if 41 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (41 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 41 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (3 ^ (D.factorization 3 + 1) * (w8Cofactor D 3)).factorization r ≤
          (M * 41).factorization r := by
        intro r
        have hexp1 : ((3 ^ (D.factorization 3 + 1)) * (w8Cofactor D 3)).factorization r =
            (3 ^ (D.factorization 3 + 1)).factorization r + (w8Cofactor D 3).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (3 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 3
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 3, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (41 : ℕ) = 3 by norm_num), add_zero]
          have hDeq2 := hexpD 3 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 41 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 3 + 1), (1 / (3 : ℚ)) ^ k) *
          I (w8Cofactor D 3) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 3 ∈ insert 41 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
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
      have htE : (((145152 : ℚ) / 99671) : ℚ) ≤ I (w8Cofactor D 3) := by
        have hle : (((193536 : ℚ) / 99671) : ℚ) ≤ (((4 : ℚ) / 3) : ℚ) * I (w8Cofactor D 3) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((145152 : ℚ) / 99671) : ℚ) = (((193536 : ℚ) / 99671) : ℚ) / (((4 : ℚ) / 3) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((4 : ℚ) / 3) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 3) (N := M * 41) (D := D) (E := w8Cofactor D 3)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 3) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 3).primeFactors, ∀ e ∈ (w8Cofactor D 3).divisors, e < 3 →
          e.factorization p ≤ w20Kappa 3 ({41} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 ({41} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 3 ({41} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 3 ({41} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 3 ({41} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 41 ≤ w20Kappa 3 ({41} : Finset ℕ) 41
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 41 ≤ (w8Cofactor D 3).factorization 41 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 41
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (41 : ℕ) ≠ 3 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => e < 3), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 11, 13, 17, 41} : Finset ℕ) (w20Kappa 3 ({41} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 3) (c := 3) (C := ({41} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((145152 : ℚ) / 99671) : ℚ) - w20Fprod ({7, 11, 13, 17, 41} : Finset ℕ) (w20Kappa 3 ({41} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => 3 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 3
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((193536 : ℚ) / 99671) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0026
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (3 : ℚ) * (D : ℚ) * ((((145152 : ℚ) / 99671) : ℚ) - w20Fprod ({7, 11, 13, 17, 41} : Finset ℕ) (w20Kappa 3 ({41} : Finset ℕ))) ≤
            (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (3 : ℚ) * (D : ℚ) * ((((145152 : ℚ) / 99671) : ℚ) - w20Fprod ({7, 11, 13, 17, 41} : Finset ℕ) (w20Kappa 3 ({41} : Finset ℕ))) ≤
              (3 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => 3 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((3 : ℚ) * ((((145152 : ℚ) / 99671) : ℚ) - w20Fprod ({7, 11, 13, 17, 41} : Finset ℕ) (w20Kappa 3 ({41} : Finset ℕ)))) =
            (3 : ℚ) * (D : ℚ) * ((((145152 : ℚ) / 99671) : ℚ) - w20Fprod ({7, 11, 13, 17, 41} : Finset ℕ) (w20Kappa 3 ({41} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((193536 : ℝ) / 99671) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((193536 : ℚ) / 99671) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((193536 : ℝ) / 99671))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((193536 : ℝ) / 99671)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((193536 : ℝ) / 99671)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((193536 : ℚ) / 99671) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have hsuppE2 : (w8Cofactor D 7).primeFactors = (insert 41 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 7 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 7).primeFactors = ({3, 11, 13, 17, 41} : Finset ℕ) := by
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
      have hexpMq : ∀ r : ℕ, (M * 41).factorization r = M.factorization r + (if 41 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (41 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 41 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (7 ^ (D.factorization 7 + 1) * (w8Cofactor D 7)).factorization r ≤
          (M * 41).factorization r := by
        intro r
        have hexp1 : ((7 ^ (D.factorization 7 + 1)) * (w8Cofactor D 7)).factorization r =
            (7 ^ (D.factorization 7 + 1)).factorization r + (w8Cofactor D 7).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (7 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 7
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 7, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (41 : ℕ) = 7 by norm_num), add_zero]
          have hDeq2 := hexpD 7 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 41 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 7 + 1), (1 / (7 : ℚ)) ^ k) *
          I (w8Cofactor D 7) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 7 ∈ insert 41 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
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
      have htE : (((165888 : ℚ) / 99671) : ℚ) ≤ I (w8Cofactor D 7) := by
        have hle : (((193536 : ℚ) / 99671) : ℚ) ≤ (((7 : ℚ) / 6) : ℚ) * I (w8Cofactor D 7) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((165888 : ℚ) / 99671) : ℚ) = (((193536 : ℚ) / 99671) : ℚ) / (((7 : ℚ) / 6) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((7 : ℚ) / 6) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 7) (N := M * 41) (D := D) (E := w8Cofactor D 7)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 7) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 7).primeFactors, ∀ e ∈ (w8Cofactor D 7).divisors, e < 7 →
          e.factorization p ≤ w20Kappa 7 ({3, 41} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 7 ({3, 41} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 7).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 7 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 7 ({3, 41} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 7 ({3, 41} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 7 ({3, 41} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 41 ≤ w20Kappa 7 ({3, 41} : Finset ℕ) 41
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 41 ≤ (w8Cofactor D 7).factorization 41 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 41
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (41 : ℕ) ≠ 7 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => e < 7), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13, 17, 41} : Finset ℕ) (w20Kappa 7 ({3, 41} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 7) (c := 7) (C := ({3, 41} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((165888 : ℚ) / 99671) : ℚ) - w20Fprod ({3, 11, 13, 17, 41} : Finset ℕ) (w20Kappa 7 ({3, 41} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => 7 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 7
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((193536 : ℚ) / 99671) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0027
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (7 : ℚ) * (D : ℚ) * ((((165888 : ℚ) / 99671) : ℚ) - w20Fprod ({3, 11, 13, 17, 41} : Finset ℕ) (w20Kappa 7 ({3, 41} : Finset ℕ))) ≤
            (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (7 : ℚ) * (D : ℚ) * ((((165888 : ℚ) / 99671) : ℚ) - w20Fprod ({3, 11, 13, 17, 41} : Finset ℕ) (w20Kappa 7 ({3, 41} : Finset ℕ))) ≤
              (7 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => 7 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((7 : ℚ) * ((((165888 : ℚ) / 99671) : ℚ) - w20Fprod ({3, 11, 13, 17, 41} : Finset ℕ) (w20Kappa 7 ({3, 41} : Finset ℕ)))) =
            (7 : ℚ) * (D : ℚ) * ((((165888 : ℚ) / 99671) : ℚ) - w20Fprod ({3, 11, 13, 17, 41} : Finset ℕ) (w20Kappa 7 ({3, 41} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((193536 : ℝ) / 99671) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((193536 : ℚ) / 99671) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((193536 : ℝ) / 99671))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((193536 : ℝ) / 99671)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((193536 : ℝ) / 99671)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((193536 : ℚ) / 99671) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have hsuppE2 : (w8Cofactor D 11).primeFactors = (insert 41 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 11 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 11).primeFactors = ({3, 7, 13, 17, 41} : Finset ℕ) := by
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
      have hexpMq : ∀ r : ℕ, (M * 41).factorization r = M.factorization r + (if 41 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (41 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 41 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (11 ^ (D.factorization 11 + 1) * (w8Cofactor D 11)).factorization r ≤
          (M * 41).factorization r := by
        intro r
        have hexp1 : ((11 ^ (D.factorization 11 + 1)) * (w8Cofactor D 11)).factorization r =
            (11 ^ (D.factorization 11 + 1)).factorization r + (w8Cofactor D 11).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (11 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 11
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 11, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (41 : ℕ) = 11 by norm_num), add_zero]
          have hDeq2 := hexpD 11 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 41 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 11 + 1), (1 / (11 : ℚ)) ^ k) *
          I (w8Cofactor D 11) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 11 ∈ insert 41 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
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
      have htE : (((1935360 : ℚ) / 1096381) : ℚ) ≤ I (w8Cofactor D 11) := by
        have hle : (((193536 : ℚ) / 99671) : ℚ) ≤ (((11 : ℚ) / 10) : ℚ) * I (w8Cofactor D 11) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((1935360 : ℚ) / 1096381) : ℚ) = (((193536 : ℚ) / 99671) : ℚ) / (((11 : ℚ) / 10) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((11 : ℚ) / 10) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 11) (N := M * 41) (D := D) (E := w8Cofactor D 11)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 11) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 11).primeFactors, ∀ e ∈ (w8Cofactor D 11).divisors, e < 11 →
          e.factorization p ≤ w20Kappa 11 ({3, 41} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 11 ({3, 41} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 11).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 11 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 7 ≤ w20Kappa 11 ({3, 41} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 11 ({3, 41} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 11 ({3, 41} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 41 ≤ w20Kappa 11 ({3, 41} : Finset ℕ) 41
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 41 ≤ (w8Cofactor D 11).factorization 41 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 41
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (41 : ℕ) ≠ 11 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => e < 11), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13, 17, 41} : Finset ℕ) (w20Kappa 11 ({3, 41} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 11) (c := 11) (C := ({3, 41} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((1935360 : ℚ) / 1096381) : ℚ) - w20Fprod ({3, 7, 13, 17, 41} : Finset ℕ) (w20Kappa 11 ({3, 41} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => 11 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 11
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((193536 : ℚ) / 99671) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0028
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (11 : ℚ) * (D : ℚ) * ((((1935360 : ℚ) / 1096381) : ℚ) - w20Fprod ({3, 7, 13, 17, 41} : Finset ℕ) (w20Kappa 11 ({3, 41} : Finset ℕ))) ≤
            (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (11 : ℚ) * (D : ℚ) * ((((1935360 : ℚ) / 1096381) : ℚ) - w20Fprod ({3, 7, 13, 17, 41} : Finset ℕ) (w20Kappa 11 ({3, 41} : Finset ℕ))) ≤
              (11 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => 11 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((11 : ℚ) * ((((1935360 : ℚ) / 1096381) : ℚ) - w20Fprod ({3, 7, 13, 17, 41} : Finset ℕ) (w20Kappa 11 ({3, 41} : Finset ℕ)))) =
            (11 : ℚ) * (D : ℚ) * ((((1935360 : ℚ) / 1096381) : ℚ) - w20Fprod ({3, 7, 13, 17, 41} : Finset ℕ) (w20Kappa 11 ({3, 41} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((193536 : ℝ) / 99671) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((193536 : ℚ) / 99671) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((193536 : ℝ) / 99671))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((193536 : ℝ) / 99671)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((193536 : ℝ) / 99671)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((193536 : ℚ) / 99671) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have hsuppE2 : (w8Cofactor D 13).primeFactors = (insert 41 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 13 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 13).primeFactors = ({3, 7, 11, 17, 41} : Finset ℕ) := by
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
      have hexpMq : ∀ r : ℕ, (M * 41).factorization r = M.factorization r + (if 41 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (41 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 41 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (13 ^ (D.factorization 13 + 1) * (w8Cofactor D 13)).factorization r ≤
          (M * 41).factorization r := by
        intro r
        have hexp1 : ((13 ^ (D.factorization 13 + 1)) * (w8Cofactor D 13)).factorization r =
            (13 ^ (D.factorization 13 + 1)).factorization r + (w8Cofactor D 13).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (13 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 13
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 13, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (41 : ℕ) = 13 by norm_num), add_zero]
          have hDeq2 := hexpD 13 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 41 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 13 + 1), (1 / (13 : ℚ)) ^ k) *
          I (w8Cofactor D 13) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 13 ∈ insert 41 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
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
      have htE : (((2322432 : ℚ) / 1295723) : ℚ) ≤ I (w8Cofactor D 13) := by
        have hle : (((193536 : ℚ) / 99671) : ℚ) ≤ (((13 : ℚ) / 12) : ℚ) * I (w8Cofactor D 13) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((2322432 : ℚ) / 1295723) : ℚ) = (((193536 : ℚ) / 99671) : ℚ) / (((13 : ℚ) / 12) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((13 : ℚ) / 12) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 13) (N := M * 41) (D := D) (E := w8Cofactor D 13)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 13) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 13).primeFactors, ∀ e ∈ (w8Cofactor D 13).divisors, e < 13 →
          e.factorization p ≤ w20Kappa 13 ({3, 41} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 13 ({3, 41} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 13).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 13 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 7 ≤ w20Kappa 13 ({3, 41} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 13 ({3, 41} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 13 ({3, 41} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 41 ≤ w20Kappa 13 ({3, 41} : Finset ℕ) 41
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 41 ≤ (w8Cofactor D 13).factorization 41 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 41
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (41 : ℕ) ≠ 13 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => e < 13), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 11, 17, 41} : Finset ℕ) (w20Kappa 13 ({3, 41} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 13) (c := 13) (C := ({3, 41} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((2322432 : ℚ) / 1295723) : ℚ) - w20Fprod ({3, 7, 11, 17, 41} : Finset ℕ) (w20Kappa 13 ({3, 41} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => 13 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 13
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((193536 : ℚ) / 99671) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0029
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (13 : ℚ) * (D : ℚ) * ((((2322432 : ℚ) / 1295723) : ℚ) - w20Fprod ({3, 7, 11, 17, 41} : Finset ℕ) (w20Kappa 13 ({3, 41} : Finset ℕ))) ≤
            (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (13 : ℚ) * (D : ℚ) * ((((2322432 : ℚ) / 1295723) : ℚ) - w20Fprod ({3, 7, 11, 17, 41} : Finset ℕ) (w20Kappa 13 ({3, 41} : Finset ℕ))) ≤
              (13 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => 13 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((13 : ℚ) * ((((2322432 : ℚ) / 1295723) : ℚ) - w20Fprod ({3, 7, 11, 17, 41} : Finset ℕ) (w20Kappa 13 ({3, 41} : Finset ℕ)))) =
            (13 : ℚ) * (D : ℚ) * ((((2322432 : ℚ) / 1295723) : ℚ) - w20Fprod ({3, 7, 11, 17, 41} : Finset ℕ) (w20Kappa 13 ({3, 41} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((193536 : ℝ) / 99671) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((193536 : ℚ) / 99671) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((193536 : ℝ) / 99671))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((193536 : ℝ) / 99671)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((193536 : ℝ) / 99671)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((193536 : ℚ) / 99671) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have hsuppE2 : (w8Cofactor D 17).primeFactors = (insert 41 ({3, 7, 11, 13, 17} : Finset ℕ)).erase 17 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 17).primeFactors = ({3, 7, 11, 13, 41} : Finset ℕ) := by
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
      have hexpMq : ∀ r : ℕ, (M * 41).factorization r = M.factorization r + (if 41 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (41 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 41 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (17 ^ (D.factorization 17 + 1) * (w8Cofactor D 17)).factorization r ≤
          (M * 41).factorization r := by
        intro r
        have hexp1 : ((17 ^ (D.factorization 17 + 1)) * (w8Cofactor D 17)).factorization r =
            (17 ^ (D.factorization 17 + 1)).factorization r + (w8Cofactor D 17).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (17 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 17
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 17, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (41 : ℕ) = 17 by norm_num), add_zero]
          have hDeq2 := hexpD 17 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 41 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 17 + 1), (1 / (17 : ℚ)) ^ k) *
          I (w8Cofactor D 17) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 17 ∈ insert 41 ({3, 7, 11, 13, 17} : Finset ℕ) from by simp)]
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
      have htE : (((3096576 : ℚ) / 1694407) : ℚ) ≤ I (w8Cofactor D 17) := by
        have hle : (((193536 : ℚ) / 99671) : ℚ) ≤ (((17 : ℚ) / 16) : ℚ) * I (w8Cofactor D 17) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((3096576 : ℚ) / 1694407) : ℚ) = (((193536 : ℚ) / 99671) : ℚ) / (((17 : ℚ) / 16) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((17 : ℚ) / 16) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 17) (N := M * 41) (D := D) (E := w8Cofactor D 17)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 17) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 17).primeFactors, ∀ e ∈ (w8Cofactor D 17).divisors, e < 17 →
          e.factorization p ≤ w20Kappa 17 ({3, 41} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 17 ({3, 41} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 17).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 17 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 7 ≤ w20Kappa 17 ({3, 41} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 17 ({3, 41} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 17 ({3, 41} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 41 ≤ w20Kappa 17 ({3, 41} : Finset ℕ) 41
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 41 ≤ (w8Cofactor D 17).factorization 41 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 41
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (41 : ℕ) ≠ 17 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => e < 17), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 11, 13, 41} : Finset ℕ) (w20Kappa 17 ({3, 41} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 17) (c := 17) (C := ({3, 41} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((3096576 : ℚ) / 1694407) : ℚ) - w20Fprod ({3, 7, 11, 13, 41} : Finset ℕ) (w20Kappa 17 ({3, 41} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => 17 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 17
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((193536 : ℚ) / 99671) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Apvqd_0030
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (17 : ℚ) * (D : ℚ) * ((((3096576 : ℚ) / 1694407) : ℚ) - w20Fprod ({3, 7, 11, 13, 41} : Finset ℕ) (w20Kappa 17 ({3, 41} : Finset ℕ))) ≤
            (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (17 : ℚ) * (D : ℚ) * ((((3096576 : ℚ) / 1694407) : ℚ) - w20Fprod ({3, 7, 11, 13, 41} : Finset ℕ) (w20Kappa 17 ({3, 41} : Finset ℕ))) ≤
              (17 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => 17 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((17 : ℚ) * ((((3096576 : ℚ) / 1694407) : ℚ) - w20Fprod ({3, 7, 11, 13, 41} : Finset ℕ) (w20Kappa 17 ({3, 41} : Finset ℕ)))) =
            (17 : ℚ) * (D : ℚ) * ((((3096576 : ℚ) / 1694407) : ℚ) - w20Fprod ({3, 7, 11, 13, 41} : Finset ℕ) (w20Kappa 17 ({3, 41} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((193536 : ℝ) / 99671) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((193536 : ℚ) / 99671) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((193536 : ℝ) / 99671))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((193536 : ℝ) / 99671)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((193536 : ℝ) / 99671)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((193536 : ℚ) / 99671) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]

end Erdos470
