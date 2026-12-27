import Erdos470.StepCost53h0
import Erdos470.StepCost53h6
import Mathlib.Tactic

namespace Erdos470



open Finset

set_option maxHeartbeats 25600000 in
theorem w20gapB_qd_PV_b1_q13 {M q D D' : ℕ} (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaB M) (hDmem : D ∈ (M * q).properDivisors) (hgt : 100000000 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({3, 11, 17, 19, 23} : Finset ℕ)) (hqmem : q ∈ w12QsB)
    (hb3 : D.factorization 3 ≤ 1) (hqeq : q = 13) :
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
  have hb3eqD : D.factorization 3 = 1 := by omega
  · have htD : (((1935360 : ℚ) / 1062347) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 13 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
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
          exact hf19
        · show (1 : ℕ) ≤ D.factorization 23
          rw [hexpD 23 (haqD 23 (by decide))]
          exact hf23)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 13 ({3, 11, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 13 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((1935360 : ℚ) / 1062347) := by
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
      have hsuppE2 : (w8Cofactor D 3).primeFactors = (insert 13 ({3, 11, 17, 19, 23} : Finset ℕ)).erase 3 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 3).primeFactors = ({11, 13, 17, 19, 23} : Finset ℕ) := by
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
      have hexpMq : ∀ r : ℕ, (M * 13).factorization r = M.factorization r + (if 13 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (13 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 13 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (3 ^ (D.factorization 3 + 1) * (w8Cofactor D 3)).factorization r ≤
          (M * 13).factorization r := by
        intro r
        have hexp1 : ((3 ^ (D.factorization 3 + 1)) * (w8Cofactor D 3)).factorization r =
            (3 ^ (D.factorization 3 + 1)).factorization r + (w8Cofactor D 3).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (3 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 3
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 3, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (13 : ℕ) = 3 by norm_num), add_zero]
          have hDeq2 := hexpD 3 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 13 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 3 + 1), (1 / (3 : ℚ)) ^ k) *
          I (w8Cofactor D 3) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 3 ∈ insert 13 ({3, 11, 17, 19, 23} : Finset ℕ) from by simp)]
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
      have htE : (((1451520 : ℚ) / 1062347) : ℚ) ≤ I (w8Cofactor D 3) := by
        have hle : (((1935360 : ℚ) / 1062347) : ℚ) ≤ (((4 : ℚ) / 3) : ℚ) * I (w8Cofactor D 3) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((1451520 : ℚ) / 1062347) : ℚ) = (((1935360 : ℚ) / 1062347) : ℚ) / (((4 : ℚ) / 3) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((4 : ℚ) / 3) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 3) (N := M * 13) (D := D) (E := w8Cofactor D 3)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 3) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 3).primeFactors, ∀ e ∈ (w8Cofactor D 3).divisors, e < 3 →
          e.factorization p ≤ w20Kappa 3 ({13} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 3 ({13} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 3 ({13} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 13 ≤ (w8Cofactor D 3).factorization 13 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 13
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (13 : ℕ) ≠ 3 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 3 ({13} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 19 ≤ w20Kappa 3 ({13} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 23 ≤ w20Kappa 3 ({13} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => e < 3), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 13, 17, 19, 23} : Finset ℕ) (w20Kappa 3 ({13} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 3) (c := 3) (C := ({13} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((1451520 : ℚ) / 1062347) : ℚ) - w20Fprod ({11, 13, 17, 19, 23} : Finset ℕ) (w20Kappa 3 ({13} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => 3 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 3
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1935360 : ℚ) / 1062347) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bpvqd_0006
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (3 : ℚ) * (D : ℚ) * ((((1451520 : ℚ) / 1062347) : ℚ) - w20Fprod ({11, 13, 17, 19, 23} : Finset ℕ) (w20Kappa 3 ({13} : Finset ℕ))) ≤
            (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (3 : ℚ) * (D : ℚ) * ((((1451520 : ℚ) / 1062347) : ℚ) - w20Fprod ({11, 13, 17, 19, 23} : Finset ℕ) (w20Kappa 3 ({13} : Finset ℕ))) ≤
              (3 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => 3 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((3 : ℚ) * ((((1451520 : ℚ) / 1062347) : ℚ) - w20Fprod ({11, 13, 17, 19, 23} : Finset ℕ) (w20Kappa 3 ({13} : Finset ℕ)))) =
            (3 : ℚ) * (D : ℚ) * ((((1451520 : ℚ) / 1062347) : ℚ) - w20Fprod ({11, 13, 17, 19, 23} : Finset ℕ) (w20Kappa 3 ({13} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((1935360 : ℝ) / 1062347) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((1935360 : ℚ) / 1062347) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1935360 : ℝ) / 1062347))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((1935360 : ℝ) / 1062347)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1935360 : ℝ) / 1062347)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1935360 : ℚ) / 1062347) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have hsuppE2 : (w8Cofactor D 11).primeFactors = (insert 13 ({3, 11, 17, 19, 23} : Finset ℕ)).erase 11 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 11).primeFactors = ({3, 13, 17, 19, 23} : Finset ℕ) := by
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
      have hexpMq : ∀ r : ℕ, (M * 13).factorization r = M.factorization r + (if 13 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (13 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 13 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (11 ^ (D.factorization 11 + 1) * (w8Cofactor D 11)).factorization r ≤
          (M * 13).factorization r := by
        intro r
        have hexp1 : ((11 ^ (D.factorization 11 + 1)) * (w8Cofactor D 11)).factorization r =
            (11 ^ (D.factorization 11 + 1)).factorization r + (w8Cofactor D 11).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (11 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 11
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 11, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (13 : ℕ) = 11 by norm_num), add_zero]
          have hDeq2 := hexpD 11 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 13 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 11 + 1), (1 / (11 : ℚ)) ^ k) *
          I (w8Cofactor D 11) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 11 ∈ insert 13 ({3, 11, 17, 19, 23} : Finset ℕ) from by simp)]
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
      have htE : (((19353600 : ℚ) / 11685817) : ℚ) ≤ I (w8Cofactor D 11) := by
        have hle : (((1935360 : ℚ) / 1062347) : ℚ) ≤ (((11 : ℚ) / 10) : ℚ) * I (w8Cofactor D 11) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((19353600 : ℚ) / 11685817) : ℚ) = (((1935360 : ℚ) / 1062347) : ℚ) / (((11 : ℚ) / 10) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((11 : ℚ) / 10) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 11) (N := M * 13) (D := D) (E := w8Cofactor D 11)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 11) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 11).primeFactors, ∀ e ∈ (w8Cofactor D 11).divisors, e < 11 →
          e.factorization p ≤ w20Kappa 11 ({3, 13} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 11 ({3, 13} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 11).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 11 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 11 ({3, 13} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 13 ≤ (w8Cofactor D 11).factorization 13 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 13
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (13 : ℕ) ≠ 11 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 11 ({3, 13} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 19 ≤ w20Kappa 11 ({3, 13} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 23 ≤ w20Kappa 11 ({3, 13} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => e < 11), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 13, 17, 19, 23} : Finset ℕ) (w20Kappa 11 ({3, 13} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 11) (c := 11) (C := ({3, 13} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((19353600 : ℚ) / 11685817) : ℚ) - w20Fprod ({3, 13, 17, 19, 23} : Finset ℕ) (w20Kappa 11 ({3, 13} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => 11 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 11
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1935360 : ℚ) / 1062347) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bpvqd_0007
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (11 : ℚ) * (D : ℚ) * ((((19353600 : ℚ) / 11685817) : ℚ) - w20Fprod ({3, 13, 17, 19, 23} : Finset ℕ) (w20Kappa 11 ({3, 13} : Finset ℕ))) ≤
            (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (11 : ℚ) * (D : ℚ) * ((((19353600 : ℚ) / 11685817) : ℚ) - w20Fprod ({3, 13, 17, 19, 23} : Finset ℕ) (w20Kappa 11 ({3, 13} : Finset ℕ))) ≤
              (11 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => 11 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((11 : ℚ) * ((((19353600 : ℚ) / 11685817) : ℚ) - w20Fprod ({3, 13, 17, 19, 23} : Finset ℕ) (w20Kappa 11 ({3, 13} : Finset ℕ)))) =
            (11 : ℚ) * (D : ℚ) * ((((19353600 : ℚ) / 11685817) : ℚ) - w20Fprod ({3, 13, 17, 19, 23} : Finset ℕ) (w20Kappa 11 ({3, 13} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((1935360 : ℝ) / 1062347) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((1935360 : ℚ) / 1062347) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1935360 : ℝ) / 1062347))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((1935360 : ℝ) / 1062347)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1935360 : ℝ) / 1062347)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1935360 : ℚ) / 1062347) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have hsuppE2 : (w8Cofactor D 17).primeFactors = (insert 13 ({3, 11, 17, 19, 23} : Finset ℕ)).erase 17 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 17).primeFactors = ({3, 11, 13, 19, 23} : Finset ℕ) := by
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
      have hexpMq : ∀ r : ℕ, (M * 13).factorization r = M.factorization r + (if 13 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (13 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 13 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (17 ^ (D.factorization 17 + 1) * (w8Cofactor D 17)).factorization r ≤
          (M * 13).factorization r := by
        intro r
        have hexp1 : ((17 ^ (D.factorization 17 + 1)) * (w8Cofactor D 17)).factorization r =
            (17 ^ (D.factorization 17 + 1)).factorization r + (w8Cofactor D 17).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (17 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 17
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 17, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (13 : ℕ) = 17 by norm_num), add_zero]
          have hDeq2 := hexpD 17 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 13 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 17 + 1), (1 / (17 : ℚ)) ^ k) *
          I (w8Cofactor D 17) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 17 ∈ insert 13 ({3, 11, 17, 19, 23} : Finset ℕ) from by simp)]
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
      have htE : (((30965760 : ℚ) / 18059899) : ℚ) ≤ I (w8Cofactor D 17) := by
        have hle : (((1935360 : ℚ) / 1062347) : ℚ) ≤ (((17 : ℚ) / 16) : ℚ) * I (w8Cofactor D 17) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((30965760 : ℚ) / 18059899) : ℚ) = (((1935360 : ℚ) / 1062347) : ℚ) / (((17 : ℚ) / 16) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((17 : ℚ) / 16) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 17) (N := M * 13) (D := D) (E := w8Cofactor D 17)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 17) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 17).primeFactors, ∀ e ∈ (w8Cofactor D 17).divisors, e < 17 →
          e.factorization p ≤ w20Kappa 17 ({3, 13} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 17 ({3, 13} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 17).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 17 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 17 ({3, 13} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 17 ({3, 13} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 13 ≤ (w8Cofactor D 17).factorization 13 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 13
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (13 : ℕ) ≠ 17 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 19 ≤ w20Kappa 17 ({3, 13} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 23 ≤ w20Kappa 17 ({3, 13} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => e < 17), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13, 19, 23} : Finset ℕ) (w20Kappa 17 ({3, 13} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 17) (c := 17) (C := ({3, 13} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((30965760 : ℚ) / 18059899) : ℚ) - w20Fprod ({3, 11, 13, 19, 23} : Finset ℕ) (w20Kappa 17 ({3, 13} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => 17 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 17
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1935360 : ℚ) / 1062347) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bpvqd_0008
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (17 : ℚ) * (D : ℚ) * ((((30965760 : ℚ) / 18059899) : ℚ) - w20Fprod ({3, 11, 13, 19, 23} : Finset ℕ) (w20Kappa 17 ({3, 13} : Finset ℕ))) ≤
            (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (17 : ℚ) * (D : ℚ) * ((((30965760 : ℚ) / 18059899) : ℚ) - w20Fprod ({3, 11, 13, 19, 23} : Finset ℕ) (w20Kappa 17 ({3, 13} : Finset ℕ))) ≤
              (17 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => 17 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((17 : ℚ) * ((((30965760 : ℚ) / 18059899) : ℚ) - w20Fprod ({3, 11, 13, 19, 23} : Finset ℕ) (w20Kappa 17 ({3, 13} : Finset ℕ)))) =
            (17 : ℚ) * (D : ℚ) * ((((30965760 : ℚ) / 18059899) : ℚ) - w20Fprod ({3, 11, 13, 19, 23} : Finset ℕ) (w20Kappa 17 ({3, 13} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((1935360 : ℝ) / 1062347) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((1935360 : ℚ) / 1062347) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1935360 : ℝ) / 1062347))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((1935360 : ℝ) / 1062347)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1935360 : ℝ) / 1062347)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1935360 : ℚ) / 1062347) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hEdef : (w8Cofactor D 19) * 19 ^ D.factorization 19 = D :=
        Nat.div_mul_cancel (Nat.ordProj_dvd D 19)
      have hE0 : w8Cofactor D 19 ≠ 0 := by
        intro h0
        rw [h0] at hEdef
        simp at hEdef
        exact hDne hEdef.symm
      have hsuppE2 : (w8Cofactor D 19).primeFactors = (insert 13 ({3, 11, 17, 19, 23} : Finset ℕ)).erase 19 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 19).primeFactors = ({3, 11, 13, 17, 23} : Finset ℕ) := by
        rw [hsuppE2]
        decide
      have hDEeq : D = 19 ^ D.factorization 19 * (w8Cofactor D 19) := by
        rw [mul_comm]
        exact (Nat.div_mul_cancel (Nat.ordProj_dvd D 19)).symm
      have hpE : ¬ 19 ∣ (w8Cofactor D 19) := by
        have h0 := w20_exp_cofactor_self (show Nat.Prime 19 by norm_num) hDne
        intro hdvd
        have hpos := (show Nat.Prime 19 by norm_num).factorization_pos_of_dvd hE0 hdvd
        omega
      have hexpMq : ∀ r : ℕ, (M * 13).factorization r = M.factorization r + (if 13 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (13 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 13 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (19 ^ (D.factorization 19 + 1) * (w8Cofactor D 19)).factorization r ≤
          (M * 13).factorization r := by
        intro r
        have hexp1 : ((19 ^ (D.factorization 19 + 1)) * (w8Cofactor D 19)).factorization r =
            (19 ^ (D.factorization 19 + 1)).factorization r + (w8Cofactor D 19).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (19 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 19
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 19, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (13 : ℕ) = 19 by norm_num), add_zero]
          have hDeq2 := hexpD 19 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 13 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 19 + 1), (1 / (19 : ℚ)) ^ k) *
          I (w8Cofactor D 19) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 19 ∈ insert 13 ({3, 11, 17, 19, 23} : Finset ℕ) from by simp)]
        congr 1
        apply Finset.prod_congr rfl
        intro r hr
        rw [Finset.mem_erase] at hr
        rw [w20_exp_cofactor_ne (by norm_num) hDne hr.1]
      have hfbound : (∑ k ∈ Finset.range (D.factorization 19 + 1), (1 / (19 : ℚ)) ^ k) ≤ (((19 : ℚ) / 18) : ℚ) := by
        have h := w20_f_le (show Nat.Prime 19 by norm_num) (D.factorization 19)
        norm_num at h
        exact h
      have hIEnn : (0 : ℚ) ≤ I (w8Cofactor D 19) := by
        unfold I
        positivity
      have htE : (((34836480 : ℚ) / 20184593) : ℚ) ≤ I (w8Cofactor D 19) := by
        have hle : (((1935360 : ℚ) / 1062347) : ℚ) ≤ (((19 : ℚ) / 18) : ℚ) * I (w8Cofactor D 19) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((34836480 : ℚ) / 20184593) : ℚ) = (((1935360 : ℚ) / 1062347) : ℚ) / (((19 : ℚ) / 18) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((19 : ℚ) / 18) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 19) (N := M * 13) (D := D) (E := w8Cofactor D 19)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 19).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 19).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 19) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 19).primeFactors, ∀ e ∈ (w8Cofactor D 19).divisors, e < 19 →
          e.factorization p ≤ w20Kappa 19 ({3, 13} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 19 ({3, 13} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 19).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 19 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 19 ({3, 13} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 19 ({3, 13} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 13 ≤ (w8Cofactor D 19).factorization 13 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 13
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (13 : ℕ) ≠ 19 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 19 ({3, 13} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 23 ≤ w20Kappa 19 ({3, 13} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 19).divisors.filter (fun e => e < 19), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 13, 17, 23} : Finset ℕ) (w20Kappa 19 ({3, 13} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 19) (c := 19) (C := ({3, 13} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((34836480 : ℚ) / 20184593) : ℚ) - w20Fprod ({3, 11, 13, 17, 23} : Finset ℕ) (w20Kappa 19 ({3, 13} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 19).divisors.filter (fun e => 19 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 19
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1935360 : ℚ) / 1062347) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bpvqd_0009
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (19 : ℚ) * (D : ℚ) * ((((34836480 : ℚ) / 20184593) : ℚ) - w20Fprod ({3, 11, 13, 17, 23} : Finset ℕ) (w20Kappa 19 ({3, 13} : Finset ℕ))) ≤
            (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (19 : ℚ) * (D : ℚ) * ((((34836480 : ℚ) / 20184593) : ℚ) - w20Fprod ({3, 11, 13, 17, 23} : Finset ℕ) (w20Kappa 19 ({3, 13} : Finset ℕ))) ≤
              (19 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 19).divisors.filter (fun e => 19 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((19 : ℚ) * ((((34836480 : ℚ) / 20184593) : ℚ) - w20Fprod ({3, 11, 13, 17, 23} : Finset ℕ) (w20Kappa 19 ({3, 13} : Finset ℕ)))) =
            (19 : ℚ) * (D : ℚ) * ((((34836480 : ℚ) / 20184593) : ℚ) - w20Fprod ({3, 11, 13, 17, 23} : Finset ℕ) (w20Kappa 19 ({3, 13} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((1935360 : ℝ) / 1062347) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((1935360 : ℚ) / 1062347) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1935360 : ℝ) / 1062347))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((1935360 : ℝ) / 1062347)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1935360 : ℝ) / 1062347)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1935360 : ℚ) / 1062347) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hEdef : (w8Cofactor D 23) * 23 ^ D.factorization 23 = D :=
        Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
      have hE0 : w8Cofactor D 23 ≠ 0 := by
        intro h0
        rw [h0] at hEdef
        simp at hEdef
        exact hDne hEdef.symm
      have hsuppE2 : (w8Cofactor D 23).primeFactors = (insert 13 ({3, 11, 17, 19, 23} : Finset ℕ)).erase 23 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 23).primeFactors = ({3, 11, 13, 17, 19} : Finset ℕ) := by
        rw [hsuppE2]
        decide
      have hDEeq : D = 23 ^ D.factorization 23 * (w8Cofactor D 23) := by
        rw [mul_comm]
        exact (Nat.div_mul_cancel (Nat.ordProj_dvd D 23)).symm
      have hpE : ¬ 23 ∣ (w8Cofactor D 23) := by
        have h0 := w20_exp_cofactor_self (show Nat.Prime 23 by norm_num) hDne
        intro hdvd
        have hpos := (show Nat.Prime 23 by norm_num).factorization_pos_of_dvd hE0 hdvd
        omega
      have hexpMq : ∀ r : ℕ, (M * 13).factorization r = M.factorization r + (if 13 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (13 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 13 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (23 ^ (D.factorization 23 + 1) * (w8Cofactor D 23)).factorization r ≤
          (M * 13).factorization r := by
        intro r
        have hexp1 : ((23 ^ (D.factorization 23 + 1)) * (w8Cofactor D 23)).factorization r =
            (23 ^ (D.factorization 23 + 1)).factorization r + (w8Cofactor D 23).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (23 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 23
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 23, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (13 : ℕ) = 23 by norm_num), add_zero]
          have hDeq2 := hexpD 23 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 13 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 23 + 1), (1 / (23 : ℚ)) ^ k) *
          I (w8Cofactor D 23) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 23 ∈ insert 13 ({3, 11, 17, 19, 23} : Finset ℕ) from by simp)]
        congr 1
        apply Finset.prod_congr rfl
        intro r hr
        rw [Finset.mem_erase] at hr
        rw [w20_exp_cofactor_ne (by norm_num) hDne hr.1]
      have hfbound : (∑ k ∈ Finset.range (D.factorization 23 + 1), (1 / (23 : ℚ)) ^ k) ≤ (((23 : ℚ) / 22) : ℚ) := by
        have h := w20_f_le (show Nat.Prime 23 by norm_num) (D.factorization 23)
        norm_num at h
        exact h
      have hIEnn : (0 : ℚ) ≤ I (w8Cofactor D 23) := by
        unfold I
        positivity
      have htE : (((3870720 : ℚ) / 2221271) : ℚ) ≤ I (w8Cofactor D 23) := by
        have hle : (((1935360 : ℚ) / 1062347) : ℚ) ≤ (((23 : ℚ) / 22) : ℚ) * I (w8Cofactor D 23) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((3870720 : ℚ) / 2221271) : ℚ) = (((1935360 : ℚ) / 1062347) : ℚ) / (((23 : ℚ) / 22) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((23 : ℚ) / 22) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 23) (N := M * 13) (D := D) (E := w8Cofactor D 23)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 23).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 23).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 23) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 23).primeFactors, ∀ e ∈ (w8Cofactor D 23).divisors, e < 23 →
          e.factorization p ≤ w20Kappa 23 ({3, 13} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 23 ({3, 13} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 23).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 23 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 23 ({3, 13} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 13 ≤ w20Kappa 23 ({3, 13} : Finset ℕ) 13
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 13 ≤ (w8Cofactor D 23).factorization 13 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 13
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (13 : ℕ) ≠ 23 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 23 ({3, 13} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 19 ≤ w20Kappa 23 ({3, 13} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 23).divisors.filter (fun e => e < 23), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 13, 17, 19} : Finset ℕ) ({3, 13} : Finset ℕ) 23 := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 23) (c := 23) (C := ({3, 13} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact hG3
      have hsumgeE : (((3870720 : ℚ) / 2221271) : ℚ) - w20Bval ({3, 11, 13, 17, 19} : Finset ℕ) ({3, 13} : Finset ℕ) 23 ≤
          ∑ e ∈ (w8Cofactor D 23).divisors.filter (fun e => 23 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 23
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1935360 : ℚ) / 1062347) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bpvqd_0010
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (23 : ℚ) * (D : ℚ) * ((((3870720 : ℚ) / 2221271) : ℚ) - w20Bval ({3, 11, 13, 17, 19} : Finset ℕ) ({3, 13} : Finset ℕ) 23) ≤
            (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (23 : ℚ) * (D : ℚ) * ((((3870720 : ℚ) / 2221271) : ℚ) - w20Bval ({3, 11, 13, 17, 19} : Finset ℕ) ({3, 13} : Finset ℕ) 23) ≤
              (23 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 23).divisors.filter (fun e => 23 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((23 : ℚ) * ((((3870720 : ℚ) / 2221271) : ℚ) - w20Bval ({3, 11, 13, 17, 19} : Finset ℕ) ({3, 13} : Finset ℕ) 23)) =
            (23 : ℚ) * (D : ℚ) * ((((3870720 : ℚ) / 2221271) : ℚ) - w20Bval ({3, 11, 13, 17, 19} : Finset ℕ) ({3, 13} : Finset ℕ) 23) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((1935360 : ℝ) / 1062347) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((1935360 : ℚ) / 1062347) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1935360 : ℝ) / 1062347))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((1935360 : ℝ) / 1062347)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1935360 : ℝ) / 1062347)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1935360 : ℚ) / 1062347) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]




open Finset

set_option maxHeartbeats 25600000 in
theorem w20gapB_qd_PV_b1_q29 {M q D D' : ℕ} (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaB M) (hDmem : D ∈ (M * q).properDivisors) (hgt : 100000000 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({3, 11, 17, 19, 23} : Finset ℕ)) (hqmem : q ∈ w12QsB)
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
  have hb3eqD : D.factorization 3 = 1 := by omega
  · have htD : (((4147200 : ℚ) / 2369851) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 29 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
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
          exact hf19
        · show (1 : ℕ) ≤ D.factorization 23
          rw [hexpD 23 (haqD 23 (by decide))]
          exact hf23)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 29 ({3, 11, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 29 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((4147200 : ℚ) / 2369851) := by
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
      have hsuppE2 : (w8Cofactor D 3).primeFactors = (insert 29 ({3, 11, 17, 19, 23} : Finset ℕ)).erase 3 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 3).primeFactors = ({11, 17, 19, 23, 29} : Finset ℕ) := by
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
          ← Finset.mul_prod_erase _ _ (show 3 ∈ insert 29 ({3, 11, 17, 19, 23} : Finset ℕ) from by simp)]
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
      have htE : (((3110400 : ℚ) / 2369851) : ℚ) ≤ I (w8Cofactor D 3) := by
        have hle : (((4147200 : ℚ) / 2369851) : ℚ) ≤ (((4 : ℚ) / 3) : ℚ) * I (w8Cofactor D 3) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((3110400 : ℚ) / 2369851) : ℚ) = (((4147200 : ℚ) / 2369851) : ℚ) / (((4 : ℚ) / 3) : ℚ) := by norm_num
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
        · show e.factorization 11 ≤ w20Kappa 3 ({29} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 3 ({29} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 19 ≤ w20Kappa 3 ({29} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 23 ≤ w20Kappa 3 ({29} : Finset ℕ) 23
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
      have hBleE : (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => e < 3), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 17, 19, 23, 29} : Finset ℕ) (w20Kappa 3 ({29} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 3) (c := 3) (C := ({29} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((3110400 : ℚ) / 2369851) : ℚ) - w20Fprod ({11, 17, 19, 23, 29} : Finset ℕ) (w20Kappa 3 ({29} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => 3 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 3
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((4147200 : ℚ) / 2369851) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bpvqd_0011
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (3 : ℚ) * (D : ℚ) * ((((3110400 : ℚ) / 2369851) : ℚ) - w20Fprod ({11, 17, 19, 23, 29} : Finset ℕ) (w20Kappa 3 ({29} : Finset ℕ))) ≤
            (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (3 : ℚ) * (D : ℚ) * ((((3110400 : ℚ) / 2369851) : ℚ) - w20Fprod ({11, 17, 19, 23, 29} : Finset ℕ) (w20Kappa 3 ({29} : Finset ℕ))) ≤
              (3 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => 3 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((3 : ℚ) * ((((3110400 : ℚ) / 2369851) : ℚ) - w20Fprod ({11, 17, 19, 23, 29} : Finset ℕ) (w20Kappa 3 ({29} : Finset ℕ)))) =
            (3 : ℚ) * (D : ℚ) * ((((3110400 : ℚ) / 2369851) : ℚ) - w20Fprod ({11, 17, 19, 23, 29} : Finset ℕ) (w20Kappa 3 ({29} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((4147200 : ℝ) / 2369851) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((4147200 : ℚ) / 2369851) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((4147200 : ℝ) / 2369851))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((4147200 : ℝ) / 2369851)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((4147200 : ℝ) / 2369851)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((4147200 : ℚ) / 2369851) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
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
      have hsuppE2 : (w8Cofactor D 11).primeFactors = (insert 29 ({3, 11, 17, 19, 23} : Finset ℕ)).erase 11 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 11).primeFactors = ({3, 17, 19, 23, 29} : Finset ℕ) := by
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
          ← Finset.mul_prod_erase _ _ (show 11 ∈ insert 29 ({3, 11, 17, 19, 23} : Finset ℕ) from by simp)]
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
      have htE : (((41472000 : ℚ) / 26068361) : ℚ) ≤ I (w8Cofactor D 11) := by
        have hle : (((4147200 : ℚ) / 2369851) : ℚ) ≤ (((11 : ℚ) / 10) : ℚ) * I (w8Cofactor D 11) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((41472000 : ℚ) / 26068361) : ℚ) = (((4147200 : ℚ) / 2369851) : ℚ) / (((11 : ℚ) / 10) : ℚ) := by norm_num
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
        · show e.factorization 17 ≤ w20Kappa 11 ({3, 29} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 19 ≤ w20Kappa 11 ({3, 29} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 23 ≤ w20Kappa 11 ({3, 29} : Finset ℕ) 23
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
      have hBleE : (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => e < 11), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 17, 19, 23, 29} : Finset ℕ) (w20Kappa 11 ({3, 29} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 11) (c := 11) (C := ({3, 29} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((41472000 : ℚ) / 26068361) : ℚ) - w20Fprod ({3, 17, 19, 23, 29} : Finset ℕ) (w20Kappa 11 ({3, 29} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => 11 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 11
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((4147200 : ℚ) / 2369851) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bpvqd_0012
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (11 : ℚ) * (D : ℚ) * ((((41472000 : ℚ) / 26068361) : ℚ) - w20Fprod ({3, 17, 19, 23, 29} : Finset ℕ) (w20Kappa 11 ({3, 29} : Finset ℕ))) ≤
            (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (11 : ℚ) * (D : ℚ) * ((((41472000 : ℚ) / 26068361) : ℚ) - w20Fprod ({3, 17, 19, 23, 29} : Finset ℕ) (w20Kappa 11 ({3, 29} : Finset ℕ))) ≤
              (11 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => 11 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((11 : ℚ) * ((((41472000 : ℚ) / 26068361) : ℚ) - w20Fprod ({3, 17, 19, 23, 29} : Finset ℕ) (w20Kappa 11 ({3, 29} : Finset ℕ)))) =
            (11 : ℚ) * (D : ℚ) * ((((41472000 : ℚ) / 26068361) : ℚ) - w20Fprod ({3, 17, 19, 23, 29} : Finset ℕ) (w20Kappa 11 ({3, 29} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((4147200 : ℝ) / 2369851) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((4147200 : ℚ) / 2369851) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((4147200 : ℝ) / 2369851))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((4147200 : ℝ) / 2369851)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((4147200 : ℝ) / 2369851)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((4147200 : ℚ) / 2369851) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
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
      have hsuppE2 : (w8Cofactor D 17).primeFactors = (insert 29 ({3, 11, 17, 19, 23} : Finset ℕ)).erase 17 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 17).primeFactors = ({3, 11, 19, 23, 29} : Finset ℕ) := by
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
          ← Finset.mul_prod_erase _ _ (show 17 ∈ insert 29 ({3, 11, 17, 19, 23} : Finset ℕ) from by simp)]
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
      have htE : (((66355200 : ℚ) / 40287467) : ℚ) ≤ I (w8Cofactor D 17) := by
        have hle : (((4147200 : ℚ) / 2369851) : ℚ) ≤ (((17 : ℚ) / 16) : ℚ) * I (w8Cofactor D 17) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((66355200 : ℚ) / 40287467) : ℚ) = (((4147200 : ℚ) / 2369851) : ℚ) / (((17 : ℚ) / 16) : ℚ) := by norm_num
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
        · show e.factorization 11 ≤ w20Kappa 17 ({3, 29} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 19 ≤ w20Kappa 17 ({3, 29} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 23 ≤ w20Kappa 17 ({3, 29} : Finset ℕ) 23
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
      have hBleE : (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => e < 17), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 19, 23, 29} : Finset ℕ) (w20Kappa 17 ({3, 29} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 17) (c := 17) (C := ({3, 29} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((66355200 : ℚ) / 40287467) : ℚ) - w20Fprod ({3, 11, 19, 23, 29} : Finset ℕ) (w20Kappa 17 ({3, 29} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => 17 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 17
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((4147200 : ℚ) / 2369851) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bpvqd_0013
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (17 : ℚ) * (D : ℚ) * ((((66355200 : ℚ) / 40287467) : ℚ) - w20Fprod ({3, 11, 19, 23, 29} : Finset ℕ) (w20Kappa 17 ({3, 29} : Finset ℕ))) ≤
            (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (17 : ℚ) * (D : ℚ) * ((((66355200 : ℚ) / 40287467) : ℚ) - w20Fprod ({3, 11, 19, 23, 29} : Finset ℕ) (w20Kappa 17 ({3, 29} : Finset ℕ))) ≤
              (17 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => 17 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((17 : ℚ) * ((((66355200 : ℚ) / 40287467) : ℚ) - w20Fprod ({3, 11, 19, 23, 29} : Finset ℕ) (w20Kappa 17 ({3, 29} : Finset ℕ)))) =
            (17 : ℚ) * (D : ℚ) * ((((66355200 : ℚ) / 40287467) : ℚ) - w20Fprod ({3, 11, 19, 23, 29} : Finset ℕ) (w20Kappa 17 ({3, 29} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((4147200 : ℝ) / 2369851) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((4147200 : ℚ) / 2369851) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((4147200 : ℝ) / 2369851))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((4147200 : ℝ) / 2369851)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((4147200 : ℝ) / 2369851)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((4147200 : ℚ) / 2369851) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hEdef : (w8Cofactor D 19) * 19 ^ D.factorization 19 = D :=
        Nat.div_mul_cancel (Nat.ordProj_dvd D 19)
      have hE0 : w8Cofactor D 19 ≠ 0 := by
        intro h0
        rw [h0] at hEdef
        simp at hEdef
        exact hDne hEdef.symm
      have hsuppE2 : (w8Cofactor D 19).primeFactors = (insert 29 ({3, 11, 17, 19, 23} : Finset ℕ)).erase 19 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 19).primeFactors = ({3, 11, 17, 23, 29} : Finset ℕ) := by
        rw [hsuppE2]
        decide
      have hDEeq : D = 19 ^ D.factorization 19 * (w8Cofactor D 19) := by
        rw [mul_comm]
        exact (Nat.div_mul_cancel (Nat.ordProj_dvd D 19)).symm
      have hpE : ¬ 19 ∣ (w8Cofactor D 19) := by
        have h0 := w20_exp_cofactor_self (show Nat.Prime 19 by norm_num) hDne
        intro hdvd
        have hpos := (show Nat.Prime 19 by norm_num).factorization_pos_of_dvd hE0 hdvd
        omega
      have hexpMq : ∀ r : ℕ, (M * 29).factorization r = M.factorization r + (if 29 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (29 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 29 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (19 ^ (D.factorization 19 + 1) * (w8Cofactor D 19)).factorization r ≤
          (M * 29).factorization r := by
        intro r
        have hexp1 : ((19 ^ (D.factorization 19 + 1)) * (w8Cofactor D 19)).factorization r =
            (19 ^ (D.factorization 19 + 1)).factorization r + (w8Cofactor D 19).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (19 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 19
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 19, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (29 : ℕ) = 19 by norm_num), add_zero]
          have hDeq2 := hexpD 19 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 29 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 19 + 1), (1 / (19 : ℚ)) ^ k) *
          I (w8Cofactor D 19) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 19 ∈ insert 29 ({3, 11, 17, 19, 23} : Finset ℕ) from by simp)]
        congr 1
        apply Finset.prod_congr rfl
        intro r hr
        rw [Finset.mem_erase] at hr
        rw [w20_exp_cofactor_ne (by norm_num) hDne hr.1]
      have hfbound : (∑ k ∈ Finset.range (D.factorization 19 + 1), (1 / (19 : ℚ)) ^ k) ≤ (((19 : ℚ) / 18) : ℚ) := by
        have h := w20_f_le (show Nat.Prime 19 by norm_num) (D.factorization 19)
        norm_num at h
        exact h
      have hIEnn : (0 : ℚ) ≤ I (w8Cofactor D 19) := by
        unfold I
        positivity
      have htE : (((74649600 : ℚ) / 45027169) : ℚ) ≤ I (w8Cofactor D 19) := by
        have hle : (((4147200 : ℚ) / 2369851) : ℚ) ≤ (((19 : ℚ) / 18) : ℚ) * I (w8Cofactor D 19) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((74649600 : ℚ) / 45027169) : ℚ) = (((4147200 : ℚ) / 2369851) : ℚ) / (((19 : ℚ) / 18) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((19 : ℚ) / 18) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 19) (N := M * 29) (D := D) (E := w8Cofactor D 19)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 19).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 19).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 19) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 19).primeFactors, ∀ e ∈ (w8Cofactor D 19).divisors, e < 19 →
          e.factorization p ≤ w20Kappa 19 ({3, 29} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 19 ({3, 29} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 19).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 19 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 19 ({3, 29} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 19 ({3, 29} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 23 ≤ w20Kappa 19 ({3, 29} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 29 ≤ w20Kappa 19 ({3, 29} : Finset ℕ) 29
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 29 ≤ (w8Cofactor D 19).factorization 29 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 29
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (29 : ℕ) ≠ 19 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 19).divisors.filter (fun e => e < 19), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17, 23, 29} : Finset ℕ) (w20Kappa 19 ({3, 29} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 19) (c := 19) (C := ({3, 29} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((74649600 : ℚ) / 45027169) : ℚ) - w20Fprod ({3, 11, 17, 23, 29} : Finset ℕ) (w20Kappa 19 ({3, 29} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 19).divisors.filter (fun e => 19 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 19
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((4147200 : ℚ) / 2369851) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bpvqd_0014
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (19 : ℚ) * (D : ℚ) * ((((74649600 : ℚ) / 45027169) : ℚ) - w20Fprod ({3, 11, 17, 23, 29} : Finset ℕ) (w20Kappa 19 ({3, 29} : Finset ℕ))) ≤
            (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (19 : ℚ) * (D : ℚ) * ((((74649600 : ℚ) / 45027169) : ℚ) - w20Fprod ({3, 11, 17, 23, 29} : Finset ℕ) (w20Kappa 19 ({3, 29} : Finset ℕ))) ≤
              (19 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 19).divisors.filter (fun e => 19 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((19 : ℚ) * ((((74649600 : ℚ) / 45027169) : ℚ) - w20Fprod ({3, 11, 17, 23, 29} : Finset ℕ) (w20Kappa 19 ({3, 29} : Finset ℕ)))) =
            (19 : ℚ) * (D : ℚ) * ((((74649600 : ℚ) / 45027169) : ℚ) - w20Fprod ({3, 11, 17, 23, 29} : Finset ℕ) (w20Kappa 19 ({3, 29} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((4147200 : ℝ) / 2369851) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((4147200 : ℚ) / 2369851) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((4147200 : ℝ) / 2369851))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((4147200 : ℝ) / 2369851)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((4147200 : ℝ) / 2369851)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((4147200 : ℚ) / 2369851) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hEdef : (w8Cofactor D 23) * 23 ^ D.factorization 23 = D :=
        Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
      have hE0 : w8Cofactor D 23 ≠ 0 := by
        intro h0
        rw [h0] at hEdef
        simp at hEdef
        exact hDne hEdef.symm
      have hsuppE2 : (w8Cofactor D 23).primeFactors = (insert 29 ({3, 11, 17, 19, 23} : Finset ℕ)).erase 23 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 23).primeFactors = ({3, 11, 17, 19, 29} : Finset ℕ) := by
        rw [hsuppE2]
        decide
      have hDEeq : D = 23 ^ D.factorization 23 * (w8Cofactor D 23) := by
        rw [mul_comm]
        exact (Nat.div_mul_cancel (Nat.ordProj_dvd D 23)).symm
      have hpE : ¬ 23 ∣ (w8Cofactor D 23) := by
        have h0 := w20_exp_cofactor_self (show Nat.Prime 23 by norm_num) hDne
        intro hdvd
        have hpos := (show Nat.Prime 23 by norm_num).factorization_pos_of_dvd hE0 hdvd
        omega
      have hexpMq : ∀ r : ℕ, (M * 29).factorization r = M.factorization r + (if 29 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (29 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 29 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (23 ^ (D.factorization 23 + 1) * (w8Cofactor D 23)).factorization r ≤
          (M * 29).factorization r := by
        intro r
        have hexp1 : ((23 ^ (D.factorization 23 + 1)) * (w8Cofactor D 23)).factorization r =
            (23 ^ (D.factorization 23 + 1)).factorization r + (w8Cofactor D 23).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (23 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 23
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 23, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (29 : ℕ) = 23 by norm_num), add_zero]
          have hDeq2 := hexpD 23 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 29 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 23 + 1), (1 / (23 : ℚ)) ^ k) *
          I (w8Cofactor D 23) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 23 ∈ insert 29 ({3, 11, 17, 19, 23} : Finset ℕ) from by simp)]
        congr 1
        apply Finset.prod_congr rfl
        intro r hr
        rw [Finset.mem_erase] at hr
        rw [w20_exp_cofactor_ne (by norm_num) hDne hr.1]
      have hfbound : (∑ k ∈ Finset.range (D.factorization 23 + 1), (1 / (23 : ℚ)) ^ k) ≤ (((23 : ℚ) / 22) : ℚ) := by
        have h := w20_f_le (show Nat.Prime 23 by norm_num) (D.factorization 23)
        norm_num at h
        exact h
      have hIEnn : (0 : ℚ) ≤ I (w8Cofactor D 23) := by
        unfold I
        positivity
      have htE : (((8294400 : ℚ) / 4955143) : ℚ) ≤ I (w8Cofactor D 23) := by
        have hle : (((4147200 : ℚ) / 2369851) : ℚ) ≤ (((23 : ℚ) / 22) : ℚ) * I (w8Cofactor D 23) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((8294400 : ℚ) / 4955143) : ℚ) = (((4147200 : ℚ) / 2369851) : ℚ) / (((23 : ℚ) / 22) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((23 : ℚ) / 22) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 23) (N := M * 29) (D := D) (E := w8Cofactor D 23)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 23).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 23).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 23) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 23).primeFactors, ∀ e ∈ (w8Cofactor D 23).divisors, e < 23 →
          e.factorization p ≤ w20Kappa 23 ({3, 29} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 23 ({3, 29} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 23).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 23 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 23 ({3, 29} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 23 ({3, 29} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 19 ≤ w20Kappa 23 ({3, 29} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 29 ≤ w20Kappa 23 ({3, 29} : Finset ℕ) 29
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 29 ≤ (w8Cofactor D 23).factorization 29 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 29
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (29 : ℕ) ≠ 23 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 23).divisors.filter (fun e => e < 23), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 17, 19, 29} : Finset ℕ) (w20Kappa 23 ({3, 29} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 23) (c := 23) (C := ({3, 29} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((8294400 : ℚ) / 4955143) : ℚ) - w20Fprod ({3, 11, 17, 19, 29} : Finset ℕ) (w20Kappa 23 ({3, 29} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 23).divisors.filter (fun e => 23 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 23
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((4147200 : ℚ) / 2369851) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bpvqd_0015
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (23 : ℚ) * (D : ℚ) * ((((8294400 : ℚ) / 4955143) : ℚ) - w20Fprod ({3, 11, 17, 19, 29} : Finset ℕ) (w20Kappa 23 ({3, 29} : Finset ℕ))) ≤
            (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (23 : ℚ) * (D : ℚ) * ((((8294400 : ℚ) / 4955143) : ℚ) - w20Fprod ({3, 11, 17, 19, 29} : Finset ℕ) (w20Kappa 23 ({3, 29} : Finset ℕ))) ≤
              (23 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 23).divisors.filter (fun e => 23 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((23 : ℚ) * ((((8294400 : ℚ) / 4955143) : ℚ) - w20Fprod ({3, 11, 17, 19, 29} : Finset ℕ) (w20Kappa 23 ({3, 29} : Finset ℕ)))) =
            (23 : ℚ) * (D : ℚ) * ((((8294400 : ℚ) / 4955143) : ℚ) - w20Fprod ({3, 11, 17, 19, 29} : Finset ℕ) (w20Kappa 23 ({3, 29} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((4147200 : ℝ) / 2369851) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((4147200 : ℚ) / 2369851) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((4147200 : ℝ) / 2369851))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((4147200 : ℝ) / 2369851)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((4147200 : ℝ) / 2369851)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((4147200 : ℚ) / 2369851) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]




open Finset

set_option maxHeartbeats 25600000 in
theorem w20gapB_qd_PV_b1_q5 {M q D D' : ℕ} (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaB M) (hDmem : D ∈ (M * q).properDivisors) (hgt : 100000000 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({3, 11, 17, 19, 23} : Finset ℕ)) (hqmem : q ∈ w12QsB)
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
  have hb3eqD : D.factorization 3 = 1 := by omega
  · have htD : (((165888 : ℚ) / 81719) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 5 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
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
          exact hf19
        · show (1 : ℕ) ≤ D.factorization 23
          rw [hexpD 23 (haqD 23 (by decide))]
          exact hf23)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 5 ({3, 11, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 5 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((165888 : ℚ) / 81719) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
    rcases hpPV with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have h2 : (2 : ℚ) ≤ (((165888 : ℚ) / 81719) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((165888 : ℚ) / 81719) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((165888 : ℚ) / 81719) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((165888 : ℚ) / 81719) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
    · exfalso
      have h2 : (2 : ℚ) ≤ (((165888 : ℚ) / 81719) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]




open Finset

set_option maxHeartbeats 25600000 in
theorem w20gapB_qd_PV_b1_q7 {M q D D' : ℕ} (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaB M) (hDmem : D ∈ (M * q).properDivisors) (hgt : 100000000 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({3, 11, 17, 19, 23} : Finset ℕ)) (hqmem : q ∈ w12QsB)
    (hb3 : D.factorization 3 ≤ 1) (hqeq : q = 7) :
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
  have hb3eqD : D.factorization 3 = 1 := by omega
  · have htD : (((1105920 : ℚ) / 572033) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 7 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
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
          exact hf19
        · show (1 : ℕ) ≤ D.factorization 23
          rw [hexpD 23 (haqD 23 (by decide))]
          exact hf23)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 7 ({3, 11, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 7 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 1))))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((1105920 : ℚ) / 572033) := by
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
      have hsuppE2 : (w8Cofactor D 3).primeFactors = (insert 7 ({3, 11, 17, 19, 23} : Finset ℕ)).erase 3 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 3).primeFactors = ({7, 11, 17, 19, 23} : Finset ℕ) := by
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
      have hexpMq : ∀ r : ℕ, (M * 7).factorization r = M.factorization r + (if 7 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (7 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 7 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (3 ^ (D.factorization 3 + 1) * (w8Cofactor D 3)).factorization r ≤
          (M * 7).factorization r := by
        intro r
        have hexp1 : ((3 ^ (D.factorization 3 + 1)) * (w8Cofactor D 3)).factorization r =
            (3 ^ (D.factorization 3 + 1)).factorization r + (w8Cofactor D 3).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (3 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 3
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 3, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (7 : ℕ) = 3 by norm_num), add_zero]
          have hDeq2 := hexpD 3 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 7 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 3 + 1), (1 / (3 : ℚ)) ^ k) *
          I (w8Cofactor D 3) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 3 ∈ insert 7 ({3, 11, 17, 19, 23} : Finset ℕ) from by simp)]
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
      have htE : (((829440 : ℚ) / 572033) : ℚ) ≤ I (w8Cofactor D 3) := by
        have hle : (((1105920 : ℚ) / 572033) : ℚ) ≤ (((4 : ℚ) / 3) : ℚ) * I (w8Cofactor D 3) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((829440 : ℚ) / 572033) : ℚ) = (((1105920 : ℚ) / 572033) : ℚ) / (((4 : ℚ) / 3) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((4 : ℚ) / 3) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 3) (N := M * 7) (D := D) (E := w8Cofactor D 3)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 3) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 3).primeFactors, ∀ e ∈ (w8Cofactor D 3).divisors, e < 3 →
          e.factorization p ≤ w20Kappa 3 ({7} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 ({7} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 7 ≤ (w8Cofactor D 3).factorization 7 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 7
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (7 : ℕ) ≠ 3 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 3 ({7} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 3 ({7} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 19 ≤ w20Kappa 3 ({7} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 23 ≤ w20Kappa 3 ({7} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => e < 3), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 11, 17, 19, 23} : Finset ℕ) (w20Kappa 3 ({7} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 3) (c := 3) (C := ({7} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((829440 : ℚ) / 572033) : ℚ) - w20Fprod ({7, 11, 17, 19, 23} : Finset ℕ) (w20Kappa 3 ({7} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => 3 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 3
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1105920 : ℚ) / 572033) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bpvqd_0001
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (3 : ℚ) * (D : ℚ) * ((((829440 : ℚ) / 572033) : ℚ) - w20Fprod ({7, 11, 17, 19, 23} : Finset ℕ) (w20Kappa 3 ({7} : Finset ℕ))) ≤
            (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (3 : ℚ) * (D : ℚ) * ((((829440 : ℚ) / 572033) : ℚ) - w20Fprod ({7, 11, 17, 19, 23} : Finset ℕ) (w20Kappa 3 ({7} : Finset ℕ))) ≤
              (3 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => 3 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((3 : ℚ) * ((((829440 : ℚ) / 572033) : ℚ) - w20Fprod ({7, 11, 17, 19, 23} : Finset ℕ) (w20Kappa 3 ({7} : Finset ℕ)))) =
            (3 : ℚ) * (D : ℚ) * ((((829440 : ℚ) / 572033) : ℚ) - w20Fprod ({7, 11, 17, 19, 23} : Finset ℕ) (w20Kappa 3 ({7} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((1105920 : ℝ) / 572033) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((1105920 : ℚ) / 572033) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1105920 : ℝ) / 572033))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((1105920 : ℝ) / 572033)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1105920 : ℝ) / 572033)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1105920 : ℚ) / 572033) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have hsuppE2 : (w8Cofactor D 11).primeFactors = (insert 7 ({3, 11, 17, 19, 23} : Finset ℕ)).erase 11 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 11).primeFactors = ({3, 7, 17, 19, 23} : Finset ℕ) := by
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
      have hexpMq : ∀ r : ℕ, (M * 7).factorization r = M.factorization r + (if 7 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (7 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 7 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (11 ^ (D.factorization 11 + 1) * (w8Cofactor D 11)).factorization r ≤
          (M * 7).factorization r := by
        intro r
        have hexp1 : ((11 ^ (D.factorization 11 + 1)) * (w8Cofactor D 11)).factorization r =
            (11 ^ (D.factorization 11 + 1)).factorization r + (w8Cofactor D 11).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (11 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 11
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 11, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (7 : ℕ) = 11 by norm_num), add_zero]
          have hDeq2 := hexpD 11 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 7 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 11 + 1), (1 / (11 : ℚ)) ^ k) *
          I (w8Cofactor D 11) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 11 ∈ insert 7 ({3, 11, 17, 19, 23} : Finset ℕ) from by simp)]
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
      have htE : (((11059200 : ℚ) / 6292363) : ℚ) ≤ I (w8Cofactor D 11) := by
        have hle : (((1105920 : ℚ) / 572033) : ℚ) ≤ (((11 : ℚ) / 10) : ℚ) * I (w8Cofactor D 11) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((11059200 : ℚ) / 6292363) : ℚ) = (((1105920 : ℚ) / 572033) : ℚ) / (((11 : ℚ) / 10) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((11 : ℚ) / 10) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 11) (N := M * 7) (D := D) (E := w8Cofactor D 11)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 11) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 11).primeFactors, ∀ e ∈ (w8Cofactor D 11).divisors, e < 11 →
          e.factorization p ≤ w20Kappa 11 ({3, 7} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 11 ({3, 7} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 11).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 11 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 7 ≤ w20Kappa 11 ({3, 7} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 7 ≤ (w8Cofactor D 11).factorization 7 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 7
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (7 : ℕ) ≠ 11 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 11 ({3, 7} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 19 ≤ w20Kappa 11 ({3, 7} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 23 ≤ w20Kappa 11 ({3, 7} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => e < 11), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 17, 19, 23} : Finset ℕ) (w20Kappa 11 ({3, 7} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 11) (c := 11) (C := ({3, 7} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((11059200 : ℚ) / 6292363) : ℚ) - w20Fprod ({3, 7, 17, 19, 23} : Finset ℕ) (w20Kappa 11 ({3, 7} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => 11 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 11
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1105920 : ℚ) / 572033) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bpvqd_0002
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (11 : ℚ) * (D : ℚ) * ((((11059200 : ℚ) / 6292363) : ℚ) - w20Fprod ({3, 7, 17, 19, 23} : Finset ℕ) (w20Kappa 11 ({3, 7} : Finset ℕ))) ≤
            (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (11 : ℚ) * (D : ℚ) * ((((11059200 : ℚ) / 6292363) : ℚ) - w20Fprod ({3, 7, 17, 19, 23} : Finset ℕ) (w20Kappa 11 ({3, 7} : Finset ℕ))) ≤
              (11 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => 11 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((11 : ℚ) * ((((11059200 : ℚ) / 6292363) : ℚ) - w20Fprod ({3, 7, 17, 19, 23} : Finset ℕ) (w20Kappa 11 ({3, 7} : Finset ℕ)))) =
            (11 : ℚ) * (D : ℚ) * ((((11059200 : ℚ) / 6292363) : ℚ) - w20Fprod ({3, 7, 17, 19, 23} : Finset ℕ) (w20Kappa 11 ({3, 7} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((1105920 : ℝ) / 572033) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((1105920 : ℚ) / 572033) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1105920 : ℝ) / 572033))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((1105920 : ℝ) / 572033)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1105920 : ℝ) / 572033)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1105920 : ℚ) / 572033) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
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
      have hsuppE2 : (w8Cofactor D 17).primeFactors = (insert 7 ({3, 11, 17, 19, 23} : Finset ℕ)).erase 17 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 17).primeFactors = ({3, 7, 11, 19, 23} : Finset ℕ) := by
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
      have hexpMq : ∀ r : ℕ, (M * 7).factorization r = M.factorization r + (if 7 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (7 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 7 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (17 ^ (D.factorization 17 + 1) * (w8Cofactor D 17)).factorization r ≤
          (M * 7).factorization r := by
        intro r
        have hexp1 : ((17 ^ (D.factorization 17 + 1)) * (w8Cofactor D 17)).factorization r =
            (17 ^ (D.factorization 17 + 1)).factorization r + (w8Cofactor D 17).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (17 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 17
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 17, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (7 : ℕ) = 17 by norm_num), add_zero]
          have hDeq2 := hexpD 17 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 7 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 17 + 1), (1 / (17 : ℚ)) ^ k) *
          I (w8Cofactor D 17) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 17 ∈ insert 7 ({3, 11, 17, 19, 23} : Finset ℕ) from by simp)]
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
      have htE : (((17694720 : ℚ) / 9724561) : ℚ) ≤ I (w8Cofactor D 17) := by
        have hle : (((1105920 : ℚ) / 572033) : ℚ) ≤ (((17 : ℚ) / 16) : ℚ) * I (w8Cofactor D 17) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((17694720 : ℚ) / 9724561) : ℚ) = (((1105920 : ℚ) / 572033) : ℚ) / (((17 : ℚ) / 16) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((17 : ℚ) / 16) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 17) (N := M * 7) (D := D) (E := w8Cofactor D 17)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 17) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 17).primeFactors, ∀ e ∈ (w8Cofactor D 17).divisors, e < 17 →
          e.factorization p ≤ w20Kappa 17 ({3, 7} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 17 ({3, 7} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 17).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 17 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 7 ≤ w20Kappa 17 ({3, 7} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 7 ≤ (w8Cofactor D 17).factorization 7 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 7
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (7 : ℕ) ≠ 17 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 17 ({3, 7} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 19 ≤ w20Kappa 17 ({3, 7} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 23 ≤ w20Kappa 17 ({3, 7} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => e < 17), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 11, 19, 23} : Finset ℕ) (w20Kappa 17 ({3, 7} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 17) (c := 17) (C := ({3, 7} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((17694720 : ℚ) / 9724561) : ℚ) - w20Fprod ({3, 7, 11, 19, 23} : Finset ℕ) (w20Kappa 17 ({3, 7} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => 17 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 17
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1105920 : ℚ) / 572033) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bpvqd_0003
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (17 : ℚ) * (D : ℚ) * ((((17694720 : ℚ) / 9724561) : ℚ) - w20Fprod ({3, 7, 11, 19, 23} : Finset ℕ) (w20Kappa 17 ({3, 7} : Finset ℕ))) ≤
            (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (17 : ℚ) * (D : ℚ) * ((((17694720 : ℚ) / 9724561) : ℚ) - w20Fprod ({3, 7, 11, 19, 23} : Finset ℕ) (w20Kappa 17 ({3, 7} : Finset ℕ))) ≤
              (17 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => 17 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((17 : ℚ) * ((((17694720 : ℚ) / 9724561) : ℚ) - w20Fprod ({3, 7, 11, 19, 23} : Finset ℕ) (w20Kappa 17 ({3, 7} : Finset ℕ)))) =
            (17 : ℚ) * (D : ℚ) * ((((17694720 : ℚ) / 9724561) : ℚ) - w20Fprod ({3, 7, 11, 19, 23} : Finset ℕ) (w20Kappa 17 ({3, 7} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((1105920 : ℝ) / 572033) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((1105920 : ℚ) / 572033) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1105920 : ℝ) / 572033))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((1105920 : ℝ) / 572033)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1105920 : ℝ) / 572033)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1105920 : ℚ) / 572033) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hEdef : (w8Cofactor D 19) * 19 ^ D.factorization 19 = D :=
        Nat.div_mul_cancel (Nat.ordProj_dvd D 19)
      have hE0 : w8Cofactor D 19 ≠ 0 := by
        intro h0
        rw [h0] at hEdef
        simp at hEdef
        exact hDne hEdef.symm
      have hsuppE2 : (w8Cofactor D 19).primeFactors = (insert 7 ({3, 11, 17, 19, 23} : Finset ℕ)).erase 19 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 19).primeFactors = ({3, 7, 11, 17, 23} : Finset ℕ) := by
        rw [hsuppE2]
        decide
      have hDEeq : D = 19 ^ D.factorization 19 * (w8Cofactor D 19) := by
        rw [mul_comm]
        exact (Nat.div_mul_cancel (Nat.ordProj_dvd D 19)).symm
      have hpE : ¬ 19 ∣ (w8Cofactor D 19) := by
        have h0 := w20_exp_cofactor_self (show Nat.Prime 19 by norm_num) hDne
        intro hdvd
        have hpos := (show Nat.Prime 19 by norm_num).factorization_pos_of_dvd hE0 hdvd
        omega
      have hexpMq : ∀ r : ℕ, (M * 7).factorization r = M.factorization r + (if 7 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (7 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 7 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (19 ^ (D.factorization 19 + 1) * (w8Cofactor D 19)).factorization r ≤
          (M * 7).factorization r := by
        intro r
        have hexp1 : ((19 ^ (D.factorization 19 + 1)) * (w8Cofactor D 19)).factorization r =
            (19 ^ (D.factorization 19 + 1)).factorization r + (w8Cofactor D 19).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (19 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 19
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 19, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (7 : ℕ) = 19 by norm_num), add_zero]
          have hDeq2 := hexpD 19 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 7 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 19 + 1), (1 / (19 : ℚ)) ^ k) *
          I (w8Cofactor D 19) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 19 ∈ insert 7 ({3, 11, 17, 19, 23} : Finset ℕ) from by simp)]
        congr 1
        apply Finset.prod_congr rfl
        intro r hr
        rw [Finset.mem_erase] at hr
        rw [w20_exp_cofactor_ne (by norm_num) hDne hr.1]
      have hfbound : (∑ k ∈ Finset.range (D.factorization 19 + 1), (1 / (19 : ℚ)) ^ k) ≤ (((19 : ℚ) / 18) : ℚ) := by
        have h := w20_f_le (show Nat.Prime 19 by norm_num) (D.factorization 19)
        norm_num at h
        exact h
      have hIEnn : (0 : ℚ) ≤ I (w8Cofactor D 19) := by
        unfold I
        positivity
      have htE : (((19906560 : ℚ) / 10868627) : ℚ) ≤ I (w8Cofactor D 19) := by
        have hle : (((1105920 : ℚ) / 572033) : ℚ) ≤ (((19 : ℚ) / 18) : ℚ) * I (w8Cofactor D 19) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((19906560 : ℚ) / 10868627) : ℚ) = (((1105920 : ℚ) / 572033) : ℚ) / (((19 : ℚ) / 18) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((19 : ℚ) / 18) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 19) (N := M * 7) (D := D) (E := w8Cofactor D 19)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 19).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 19).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 19) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 19).primeFactors, ∀ e ∈ (w8Cofactor D 19).divisors, e < 19 →
          e.factorization p ≤ w20Kappa 19 ({3, 7} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 19 ({3, 7} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 19).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 19 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 7 ≤ w20Kappa 19 ({3, 7} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 7 ≤ (w8Cofactor D 19).factorization 7 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 7
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (7 : ℕ) ≠ 19 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 19 ({3, 7} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 19 ({3, 7} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 23 ≤ w20Kappa 19 ({3, 7} : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 19).divisors.filter (fun e => e < 19), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 11, 17, 23} : Finset ℕ) (w20Kappa 19 ({3, 7} : Finset ℕ)) := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 19) (c := 19) (C := ({3, 7} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hsumgeE : (((19906560 : ℚ) / 10868627) : ℚ) - w20Fprod ({3, 7, 11, 17, 23} : Finset ℕ) (w20Kappa 19 ({3, 7} : Finset ℕ)) ≤
          ∑ e ∈ (w8Cofactor D 19).divisors.filter (fun e => 19 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 19
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1105920 : ℚ) / 572033) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bpvqd_0004
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (19 : ℚ) * (D : ℚ) * ((((19906560 : ℚ) / 10868627) : ℚ) - w20Fprod ({3, 7, 11, 17, 23} : Finset ℕ) (w20Kappa 19 ({3, 7} : Finset ℕ))) ≤
            (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (19 : ℚ) * (D : ℚ) * ((((19906560 : ℚ) / 10868627) : ℚ) - w20Fprod ({3, 7, 11, 17, 23} : Finset ℕ) (w20Kappa 19 ({3, 7} : Finset ℕ))) ≤
              (19 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 19).divisors.filter (fun e => 19 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((19 : ℚ) * ((((19906560 : ℚ) / 10868627) : ℚ) - w20Fprod ({3, 7, 11, 17, 23} : Finset ℕ) (w20Kappa 19 ({3, 7} : Finset ℕ)))) =
            (19 : ℚ) * (D : ℚ) * ((((19906560 : ℚ) / 10868627) : ℚ) - w20Fprod ({3, 7, 11, 17, 23} : Finset ℕ) (w20Kappa 19 ({3, 7} : Finset ℕ))) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((1105920 : ℝ) / 572033) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((1105920 : ℚ) / 572033) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1105920 : ℝ) / 572033))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((1105920 : ℝ) / 572033)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1105920 : ℝ) / 572033)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1105920 : ℚ) / 572033) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hEdef : (w8Cofactor D 23) * 23 ^ D.factorization 23 = D :=
        Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
      have hE0 : w8Cofactor D 23 ≠ 0 := by
        intro h0
        rw [h0] at hEdef
        simp at hEdef
        exact hDne hEdef.symm
      have hsuppE2 : (w8Cofactor D 23).primeFactors = (insert 7 ({3, 11, 17, 19, 23} : Finset ℕ)).erase 23 := by
        rw [w20_supp_cofactor (by norm_num) hDne, hsuppD]
      have hsuppElit : (w8Cofactor D 23).primeFactors = ({3, 7, 11, 17, 19} : Finset ℕ) := by
        rw [hsuppE2]
        decide
      have hDEeq : D = 23 ^ D.factorization 23 * (w8Cofactor D 23) := by
        rw [mul_comm]
        exact (Nat.div_mul_cancel (Nat.ordProj_dvd D 23)).symm
      have hpE : ¬ 23 ∣ (w8Cofactor D 23) := by
        have h0 := w20_exp_cofactor_self (show Nat.Prime 23 by norm_num) hDne
        intro hdvd
        have hpos := (show Nat.Prime 23 by norm_num).factorization_pos_of_dvd hE0 hdvd
        omega
      have hexpMq : ∀ r : ℕ, (M * 7).factorization r = M.factorization r + (if 7 = r then 1 else 0) := by
        intro r
        rw [Nat.factorization_mul hMne (show (7 : ℕ) ≠ 0 by norm_num), Finsupp.add_apply,
          (show Nat.Prime 7 by norm_num).factorization, Finsupp.single_apply]
      have hbound : ∀ r : ℕ, (23 ^ (D.factorization 23 + 1) * (w8Cofactor D 23)).factorization r ≤
          (M * 7).factorization r := by
        intro r
        have hexp1 : ((23 ^ (D.factorization 23 + 1)) * (w8Cofactor D 23)).factorization r =
            (23 ^ (D.factorization 23 + 1)).factorization r + (w8Cofactor D 23).factorization r := by
          rw [Nat.factorization_mul (pow_ne_zero _ (show (23 : ℕ) ≠ 0 by norm_num)) hE0, Finsupp.add_apply]
        by_cases hrp : r = 23
        · subst hrp
          rw [hexp1, w20_exp_prime_pow (by norm_num) _ 23, if_pos rfl,
            w20_exp_cofactor_self (by norm_num) hDne, add_zero, hexpMq, if_neg (show ¬ (7 : ℕ) = 23 by norm_num), add_zero]
          have hDeq2 := hexpD 23 (by norm_num)
          omega
        · rw [hexp1, w20_exp_prime_pow (by norm_num) _ r, if_neg (fun h => hrp h.symm), zero_add,
            w20_exp_cofactor_ne (by norm_num) hDne hrp]
          have hle : D.factorization r ≤ M.factorization r + (if 7 = r then 1 else 0) := by
            rw [← hexpMq r]
            exact (Nat.factorization_le_iff_dvd hDne (mul_ne_zero hMne (by norm_num))).mpr hDdvdMq r
          have hMq := hexpMq r
          omega
      have hIEq : I D = (∑ k ∈ Finset.range (D.factorization 23 + 1), (1 / (23 : ℚ)) ^ k) *
          I (w8Cofactor D 23) := by
        rw [w20_I_eq_prod hDne, w20_I_eq_prod hE0, hsuppD, hsuppE2,
          ← Finset.mul_prod_erase _ _ (show 23 ∈ insert 7 ({3, 11, 17, 19, 23} : Finset ℕ) from by simp)]
        congr 1
        apply Finset.prod_congr rfl
        intro r hr
        rw [Finset.mem_erase] at hr
        rw [w20_exp_cofactor_ne (by norm_num) hDne hr.1]
      have hfbound : (∑ k ∈ Finset.range (D.factorization 23 + 1), (1 / (23 : ℚ)) ^ k) ≤ (((23 : ℚ) / 22) : ℚ) := by
        have h := w20_f_le (show Nat.Prime 23 by norm_num) (D.factorization 23)
        norm_num at h
        exact h
      have hIEnn : (0 : ℚ) ≤ I (w8Cofactor D 23) := by
        unfold I
        positivity
      have htE : (((2211840 : ℚ) / 1196069) : ℚ) ≤ I (w8Cofactor D 23) := by
        have hle : (((1105920 : ℚ) / 572033) : ℚ) ≤ (((23 : ℚ) / 22) : ℚ) * I (w8Cofactor D 23) := by
          rw [hIEq] at htD
          exact le_trans htD (mul_le_mul_of_nonneg_right hfbound hIEnn)
        have htEeq : (((2211840 : ℚ) / 1196069) : ℚ) = (((1105920 : ℚ) / 572033) : ℚ) / (((23 : ℚ) / 22) : ℚ) := by norm_num
        rw [htEeq, div_le_iff₀ (show (0 : ℚ) < (((23 : ℚ) / 22) : ℚ) by norm_num), mul_comm]
        exact hle
      have hfamEx := w20_Psi_ge_excess (p := 23) (N := M * 7) (D := D) (E := w8Cofactor D 23)
        (by norm_num) (mul_ne_zero hMne (by norm_num)) hDne hE0 hDdvdMq hDEeq hpE hbound
      have hpartE : ∀ c : ℕ, (∑ e ∈ (w8Cofactor D 23).divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
          (∑ e ∈ (w8Cofactor D 23).divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) =
          I (w8Cofactor D 23) :=
        fun c => w20_sum_inv_split (Nat.pos_of_ne_zero hE0) c
      have hκbE : ∀ p ∈ (w8Cofactor D 23).primeFactors, ∀ e ∈ (w8Cofactor D 23).divisors, e < 23 →
          e.factorization p ≤ w20Kappa 23 ({3, 7} : Finset ℕ) p := by
        intro p hpS e heD hec
        rw [hsuppElit] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 23 ({3, 7} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 3 ≤ (w8Cofactor D 23).factorization 3 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 3
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (3 : ℕ) ≠ 23 by norm_num)] at hle3
            rw [hb3eqD] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 7 ≤ w20Kappa 23 ({3, 7} : Finset ℕ) 7
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 7 ≤ (w8Cofactor D 23).factorization 7 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)).ne' hE0).mpr (Nat.mem_divisors.mp heD).1 7
            rw [w20_exp_cofactor_ne (by norm_num) hDne (show (7 : ℕ) ≠ 23 by norm_num)] at hle3
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 11 ≤ w20Kappa 23 ({3, 7} : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 17 ≤ w20Kappa 23 ({3, 7} : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
        · show e.factorization 19 ≤ w20Kappa 23 ({3, 7} : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 (Nat.pos_of_ne_zero hE0)) hec
      have hBleE : (∑ e ∈ (w8Cofactor D 23).divisors.filter (fun e => e < 23), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11, 17, 19} : Finset ℕ) ({3, 7} : Finset ℕ) 23 := by
        have hG3 := w20_sum_inv_le (D := w8Cofactor D 23) (c := 23) (C := ({3, 7} : Finset ℕ)) hE0 (by norm_num) hκbE
        rw [hsuppElit] at hG3
        exact hG3
      have hsumgeE : (((2211840 : ℚ) / 1196069) : ℚ) - w20Bval ({3, 7, 11, 17, 19} : Finset ℕ) ({3, 7} : Finset ℕ) 23 ≤
          ∑ e ∈ (w8Cofactor D 23).divisors.filter (fun e => 23 ≤ e), (1 : ℚ) / (e : ℚ) := by
        have h2 := hpartE 23
        linarith [hBleE, h2, htE]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1105920 : ℚ) / 572033) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bpvqd_0005
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hge : (23 : ℚ) * (D : ℚ) * ((((2211840 : ℚ) / 1196069) : ℚ) - w20Bval ({3, 7, 11, 17, 19} : Finset ℕ) ({3, 7} : Finset ℕ) 23) ≤
            (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
          have hle1 : (23 : ℚ) * (D : ℚ) * ((((2211840 : ℚ) / 1196069) : ℚ) - w20Bval ({3, 7, 11, 17, 19} : Finset ℕ) ({3, 7} : Finset ℕ) 23) ≤
              (23 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 23).divisors.filter (fun e => 23 ≤ e), (1 : ℚ) / (e : ℚ)) :=
            mul_le_mul_of_nonneg_left hsumgeE (by positivity)
          linarith [hle1, hfamEx]
        have hring : (D : ℚ) * ((23 : ℚ) * ((((2211840 : ℚ) / 1196069) : ℚ) - w20Bval ({3, 7, 11, 17, 19} : Finset ℕ) ({3, 7} : Finset ℕ) 23)) =
            (23 : ℚ) * (D : ℚ) * ((((2211840 : ℚ) / 1196069) : ℚ) - w20Bval ({3, 7, 11, 17, 19} : Finset ℕ) ({3, 7} : Finset ℕ) 23) := by ring
        linarith [hmul, hge, hring]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((1105920 : ℝ) / 572033) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((1105920 : ℚ) / 572033) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt := w20_sqrt_small hgt
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1105920 : ℝ) / 572033))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((1105920 : ℝ) / 572033)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1105920 : ℝ) / 572033)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1105920 : ℚ) / 572033) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]

end Erdos470
