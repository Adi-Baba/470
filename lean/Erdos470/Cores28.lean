import Erdos470.Cores21
import Mathlib.Tactic

namespace Erdos470



open Finset

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_nq_0_b1 {a b c d e q D : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({3, 11, 17, 19, 23} : Finset ℕ)) (hb3 : D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hcopDq : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
  have hDM : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := hcopDq.dvd_of_dvd_mul_right hDdvd
  have hsuppD0 : D.primeFactors = ({3, 11, 17, 19, 23} : Finset ℕ) := hSeq
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((138240 : ℚ) / 81719) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((138240 : ℚ) / 81719) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 245157 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 17, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 245157 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hFq : w20Fprod ({3, 11, 17, 19, 23} : Finset ℕ) (w20Kappa 5 ({3} : Finset ℕ)) = ((4 : ℚ) / 3) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hXq : w20Cross2 ({3, 11, 17, 19, 23} : Finset ℕ) 5 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 11, 17, 19, 23} : Finset ℕ)) ×ˢ (({3, 11, 17, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 5 ≤ x.1 * x.2 ∧ x.1 < 5 ∧ x.2 < 5) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hv0 : D.factorization 5 = 0 := w20_exp_eq_zero_of_not_dvd (by norm_num) hqD
    have hcofD : w8Cofactor D 5 = D := by simp [w8Cofactor, hv0]
    have hltq : D.factorization 5 < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5).factorization 5 := by
      have hvN : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5).factorization 5 = 1 := by
        rw [Nat.factorization_mul (by positivity) (by norm_num), Finsupp.add_apply,
          w20_exp_eq_zero_of_not_dvd (by norm_num) hqM, (by norm_num : Nat.Prime 5).factorization_self]
      rw [hv0, hvN]
      norm_num
    have hexc := w19_excess_at_of_lt (p := 5) (by norm_num) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hltq
    rw [hcofD] at hexc
    have hBq : w20Fprod D.primeFactors (w20Kappa 5 ({3} : Finset ℕ)) - w20Cross2 D.primeFactors 5 ≤ ((4 : ℚ) / 3) := by
      rw [hsuppD0, hFq, hXq]; norm_num
    have hsum := w19_sum_ge_of_threshold (by omega) (by norm_num) ht (w19_kappa_hyp_gen (by omega) hCfacts) hBq
    have hcert : (2 - ((138240 : ℚ) / 81719)) + (51 : ℚ) / (245157 : ℚ) ≤ 5 * (((138240 : ℚ) / 81719) - ((4 : ℚ) / 3)) := by norm_num
    have hPsiN := w19_excess_bmid hexc ht hsum hcert (by norm_num) hDminN (by omega)
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((138240 : ℚ) / 81719) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((138240 : ℚ) / 81719) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 245157 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 17, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 245157 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hFq : w20Fprod ({3, 11, 17, 19, 23} : Finset ℕ) (w20Kappa 7 ({3} : Finset ℕ)) = ((4 : ℚ) / 3) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hXq : w20Cross2 ({3, 11, 17, 19, 23} : Finset ℕ) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 11, 17, 19, 23} : Finset ℕ)) ×ˢ (({3, 11, 17, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hv0 : D.factorization 7 = 0 := w20_exp_eq_zero_of_not_dvd (by norm_num) hqD
    have hcofD : w8Cofactor D 7 = D := by simp [w8Cofactor, hv0]
    have hltq : D.factorization 7 < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7).factorization 7 := by
      have hvN : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7).factorization 7 = 1 := by
        rw [Nat.factorization_mul (by positivity) (by norm_num), Finsupp.add_apply,
          w20_exp_eq_zero_of_not_dvd (by norm_num) hqM, (by norm_num : Nat.Prime 7).factorization_self]
      rw [hv0, hvN]
      norm_num
    have hexc := w19_excess_at_of_lt (p := 7) (by norm_num) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hltq
    rw [hcofD] at hexc
    have hBq : w20Fprod D.primeFactors (w20Kappa 7 ({3} : Finset ℕ)) - w20Cross2 D.primeFactors 7 ≤ ((4 : ℚ) / 3) := by
      rw [hsuppD0, hFq, hXq]; norm_num
    have hsum := w19_sum_ge_of_threshold (by omega) (by norm_num) ht (w19_kappa_hyp_gen (by omega) hCfacts) hBq
    have hcert : (2 - ((138240 : ℚ) / 81719)) + (51 : ℚ) / (245157 : ℚ) ≤ 7 * (((138240 : ℚ) / 81719) - ((4 : ℚ) / 3)) := by norm_num
    have hPsiN := w19_excess_bmid hexc ht hsum hcert (by norm_num) hDminN (by omega)
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((138240 : ℚ) / 81719) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((138240 : ℚ) / 81719) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 245157 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 17, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 245157 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hFq : w20Fprod ({3, 11, 17, 19, 23} : Finset ℕ) (w20Kappa 13 ({3} : Finset ℕ)) = ((16 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hXq : w20Cross2 ({3, 11, 17, 19, 23} : Finset ℕ) 13 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11, 17, 19, 23} : Finset ℕ)) ×ˢ (({3, 11, 17, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hv0 : D.factorization 13 = 0 := w20_exp_eq_zero_of_not_dvd (by norm_num) hqD
    have hcofD : w8Cofactor D 13 = D := by simp [w8Cofactor, hv0]
    have hltq : D.factorization 13 < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13).factorization 13 := by
      have hvN : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13).factorization 13 = 1 := by
        rw [Nat.factorization_mul (by positivity) (by norm_num), Finsupp.add_apply,
          w20_exp_eq_zero_of_not_dvd (by norm_num) hqM, (by norm_num : Nat.Prime 13).factorization_self]
      rw [hv0, hvN]
      norm_num
    have hexc := w19_excess_at_of_lt (p := 13) (by norm_num) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hltq
    rw [hcofD] at hexc
    have hBq : w20Fprod D.primeFactors (w20Kappa 13 ({3} : Finset ℕ)) - w20Cross2 D.primeFactors 13 ≤ ((47 : ℚ) / 33) := by
      rw [hsuppD0, hFq, hXq]; norm_num
    have hsum := w19_sum_ge_of_threshold (by omega) (by norm_num) ht (w19_kappa_hyp_gen (by omega) hCfacts) hBq
    have hcert : (2 - ((138240 : ℚ) / 81719)) + (51 : ℚ) / (245157 : ℚ) ≤ 13 * (((138240 : ℚ) / 81719) - ((47 : ℚ) / 33)) := by norm_num
    have hPsiN := w19_excess_bmid hexc ht hsum hcert (by norm_num) hDminN (by omega)
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((138240 : ℚ) / 81719) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((138240 : ℚ) / 81719) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 245157 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 17, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 245157 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hFq : w20Fprod ({3, 11, 17, 19, 23} : Finset ℕ) (w20Kappa 29 ({3} : Finset ℕ)) = ((138240 : ℚ) / 81719) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hXq : w20Cross2 ({3, 11, 17, 19, 23} : Finset ℕ) 29 = ((25490 : ℚ) / 245157) := by
      unfold w20Cross2
      rw [show ((({3, 11, 17, 19, 23} : Finset ℕ)) ×ˢ (({3, 11, 17, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 29 ≤ x.1 * x.2 ∧ x.1 < 29 ∧ x.2 < 29) = {(3, 11), (3, 17), (3, 19), (3, 23), (11, 17), (11, 19), (11, 23), (17, 19), (17, 23), (19, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hv0 : D.factorization 29 = 0 := w20_exp_eq_zero_of_not_dvd (by norm_num) hqD
    have hcofD : w8Cofactor D 29 = D := by simp [w8Cofactor, hv0]
    have hltq : D.factorization 29 < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29).factorization 29 := by
      have hvN : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29).factorization 29 = 1 := by
        rw [Nat.factorization_mul (by positivity) (by norm_num), Finsupp.add_apply,
          w20_exp_eq_zero_of_not_dvd (by norm_num) hqM, (by norm_num : Nat.Prime 29).factorization_self]
      rw [hv0, hvN]
      norm_num
    have hexc := w19_excess_at_of_lt (p := 29) (by norm_num) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hltq
    rw [hcofD] at hexc
    have hBq : w20Fprod D.primeFactors (w20Kappa 29 ({3} : Finset ℕ)) - w20Cross2 D.primeFactors 29 ≤ ((389230 : ℚ) / 245157) := by
      rw [hsuppD0, hFq, hXq]; norm_num
    have hsum := w19_sum_ge_of_threshold (by omega) (by norm_num) ht (w19_kappa_hyp_gen (by omega) hCfacts) hBq
    have hcert : (2 - ((138240 : ℚ) / 81719)) + (51 : ℚ) / (245157 : ℚ) ≤ 29 * (((138240 : ℚ) / 81719) - ((389230 : ℚ) / 245157)) := by norm_num
    have hPsiN := w19_excess_bmid hexc ht hsum hcert (by norm_num) hDminN (by omega)
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_nq_0_b2 {a b c d e q D : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({3, 11, 17, 19, 23} : Finset ℕ)) (hb3 : ¬ D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hcopDq : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
  have hDM : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := hcopDq.dvd_of_dvd_mul_right hDdvd
  have hsuppD0 : D.primeFactors = ({3, 11, 17, 19, 23} : Finset ℕ) := hSeq
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((149760 : ℚ) / 81719) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((149760 : ℚ) / 81719) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 735471 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 17, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 735471 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hFq : w20Fprod ({3, 11, 17, 19, 23} : Finset ℕ) (w20Kappa 5 (∅ : Finset ℕ)) = ((4 : ℚ) / 3) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hXq : w20Cross2 ({3, 11, 17, 19, 23} : Finset ℕ) 5 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 11, 17, 19, 23} : Finset ℕ)) ×ˢ (({3, 11, 17, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 5 ≤ x.1 * x.2 ∧ x.1 < 5 ∧ x.2 < 5) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hv0 : D.factorization 5 = 0 := w20_exp_eq_zero_of_not_dvd (by norm_num) hqD
    have hcofD : w8Cofactor D 5 = D := by simp [w8Cofactor, hv0]
    have hltq : D.factorization 5 < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5).factorization 5 := by
      have hvN : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5).factorization 5 = 1 := by
        rw [Nat.factorization_mul (by positivity) (by norm_num), Finsupp.add_apply,
          w20_exp_eq_zero_of_not_dvd (by norm_num) hqM, (by norm_num : Nat.Prime 5).factorization_self]
      rw [hv0, hvN]
      norm_num
    have hexc := w19_excess_at_of_lt (p := 5) (by norm_num) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hltq
    rw [hcofD] at hexc
    have hBq : w20Fprod D.primeFactors (w20Kappa 5 (∅ : Finset ℕ)) - w20Cross2 D.primeFactors 5 ≤ ((4 : ℚ) / 3) := by
      rw [hsuppD0, hFq, hXq]; norm_num
    have hsum := w19_sum_ge_of_threshold (by omega) (by norm_num) ht (w19_kappa_hyp_gen (by omega) hCfacts) hBq
    have hcert : (2 - ((149760 : ℚ) / 81719)) + (51 : ℚ) / (735471 : ℚ) ≤ 5 * (((149760 : ℚ) / 81719) - ((4 : ℚ) / 3)) := by norm_num
    have hPsiN := w19_excess_bmid hexc ht hsum hcert (by norm_num) hDminN (by omega)
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((149760 : ℚ) / 81719) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((149760 : ℚ) / 81719) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 735471 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 17, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 735471 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hFq : w20Fprod ({3, 11, 17, 19, 23} : Finset ℕ) (w20Kappa 7 (∅ : Finset ℕ)) = ((4 : ℚ) / 3) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hXq : w20Cross2 ({3, 11, 17, 19, 23} : Finset ℕ) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 11, 17, 19, 23} : Finset ℕ)) ×ˢ (({3, 11, 17, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hv0 : D.factorization 7 = 0 := w20_exp_eq_zero_of_not_dvd (by norm_num) hqD
    have hcofD : w8Cofactor D 7 = D := by simp [w8Cofactor, hv0]
    have hltq : D.factorization 7 < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7).factorization 7 := by
      have hvN : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7).factorization 7 = 1 := by
        rw [Nat.factorization_mul (by positivity) (by norm_num), Finsupp.add_apply,
          w20_exp_eq_zero_of_not_dvd (by norm_num) hqM, (by norm_num : Nat.Prime 7).factorization_self]
      rw [hv0, hvN]
      norm_num
    have hexc := w19_excess_at_of_lt (p := 7) (by norm_num) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hltq
    rw [hcofD] at hexc
    have hBq : w20Fprod D.primeFactors (w20Kappa 7 (∅ : Finset ℕ)) - w20Cross2 D.primeFactors 7 ≤ ((4 : ℚ) / 3) := by
      rw [hsuppD0, hFq, hXq]; norm_num
    have hsum := w19_sum_ge_of_threshold (by omega) (by norm_num) ht (w19_kappa_hyp_gen (by omega) hCfacts) hBq
    have hcert : (2 - ((149760 : ℚ) / 81719)) + (51 : ℚ) / (735471 : ℚ) ≤ 7 * (((149760 : ℚ) / 81719) - ((4 : ℚ) / 3)) := by norm_num
    have hPsiN := w19_excess_bmid hexc ht hsum hcert (by norm_num) hDminN (by omega)
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((149760 : ℚ) / 81719) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((149760 : ℚ) / 81719) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 735471 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 17, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 735471 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hFq : w20Fprod ({3, 11, 17, 19, 23} : Finset ℕ) (w20Kappa 13 (∅ : Finset ℕ)) = ((52 : ℚ) / 33) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hXq : w20Cross2 ({3, 11, 17, 19, 23} : Finset ℕ) 13 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11, 17, 19, 23} : Finset ℕ)) ×ˢ (({3, 11, 17, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hv0 : D.factorization 13 = 0 := w20_exp_eq_zero_of_not_dvd (by norm_num) hqD
    have hcofD : w8Cofactor D 13 = D := by simp [w8Cofactor, hv0]
    have hltq : D.factorization 13 < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13).factorization 13 := by
      have hvN : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13).factorization 13 = 1 := by
        rw [Nat.factorization_mul (by positivity) (by norm_num), Finsupp.add_apply,
          w20_exp_eq_zero_of_not_dvd (by norm_num) hqM, (by norm_num : Nat.Prime 13).factorization_self]
      rw [hv0, hvN]
      norm_num
    have hexc := w19_excess_at_of_lt (p := 13) (by norm_num) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hltq
    rw [hcofD] at hexc
    have hBq : w20Fprod D.primeFactors (w20Kappa 13 (∅ : Finset ℕ)) - w20Cross2 D.primeFactors 13 ≤ ((17 : ℚ) / 11) := by
      rw [hsuppD0, hFq, hXq]; norm_num
    have hsum := w19_sum_ge_of_threshold (by omega) (by norm_num) ht (w19_kappa_hyp_gen (by omega) hCfacts) hBq
    have hcert : (2 - ((149760 : ℚ) / 81719)) + (51 : ℚ) / (735471 : ℚ) ≤ 13 * (((149760 : ℚ) / 81719) - ((17 : ℚ) / 11)) := by norm_num
    have hPsiN := w19_excess_bmid hexc ht hsum hcert (by norm_num) hDminN (by omega)
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((149760 : ℚ) / 81719) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((149760 : ℚ) / 81719) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 735471 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 17, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 735471 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hFq : w20Fprod ({3, 11, 17, 19, 23} : Finset ℕ) (w20Kappa 29 (∅ : Finset ℕ)) = ((153600 : ℚ) / 81719) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hXq : w20Cross2 ({3, 11, 17, 19, 23} : Finset ℕ) 29 = ((25490 : ℚ) / 245157) := by
      unfold w20Cross2
      rw [show ((({3, 11, 17, 19, 23} : Finset ℕ)) ×ˢ (({3, 11, 17, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 29 ≤ x.1 * x.2 ∧ x.1 < 29 ∧ x.2 < 29) = {(3, 11), (3, 17), (3, 19), (3, 23), (11, 17), (11, 19), (11, 23), (17, 19), (17, 23), (19, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hv0 : D.factorization 29 = 0 := w20_exp_eq_zero_of_not_dvd (by norm_num) hqD
    have hcofD : w8Cofactor D 29 = D := by simp [w8Cofactor, hv0]
    have hltq : D.factorization 29 < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29).factorization 29 := by
      have hvN : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29).factorization 29 = 1 := by
        rw [Nat.factorization_mul (by positivity) (by norm_num), Finsupp.add_apply,
          w20_exp_eq_zero_of_not_dvd (by norm_num) hqM, (by norm_num : Nat.Prime 29).factorization_self]
      rw [hv0, hvN]
      norm_num
    have hexc := w19_excess_at_of_lt (p := 29) (by norm_num) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hltq
    rw [hcofD] at hexc
    have hBq : w20Fprod D.primeFactors (w20Kappa 29 (∅ : Finset ℕ)) - w20Cross2 D.primeFactors 29 ≤ ((435310 : ℚ) / 245157) := by
      rw [hsuppD0, hFq, hXq]; norm_num
    have hsum := w19_sum_ge_of_threshold (by omega) (by norm_num) ht (w19_kappa_hyp_gen (by omega) hCfacts) hBq
    have hcert : (2 - ((149760 : ℚ) / 81719)) + (51 : ℚ) / (735471 : ℚ) ≤ 29 * (((149760 : ℚ) / 81719) - ((435310 : ℚ) / 245157)) := by norm_num
    have hPsiN := w19_excess_bmid hexc ht hsum hcert (by norm_num) hDminN (by omega)
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_nq_1_b1 {a b c d e q D : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({3, 11, 17, 19} : Finset ℕ)) (hb3 : D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hcopDq : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
  have hDM : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := hcopDq.dvd_of_dvd_mul_right hDdvd
  have hsuppD0 : D.primeFactors = ({3, 11, 17, 19} : Finset ℕ) := hSeq
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((5760 : ℚ) / 3553) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 17, 19} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((5760 : ℚ) / 3553) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 10659 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 17, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 17, 19} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 17, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) = 10659 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 4332 ≤ D := by
        have hED0 : w8Cofactor D 19 * 19 ^ D.factorization 19 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 19)
        have hres0 : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 19 ^ 1 ≤ 19 ^ D.factorization 19 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 19 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 19) * 19 ^ 1 ≤ w8Cofactor D 19 * 19 ^ D.factorization 19 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 4332 = (12 * 19) * 19 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hmissD : ∀ r ∈ ({23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({23} : Finset ℕ) ⊆ (∏ r ∈ ({23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({23} : Finset ℕ), r) = 23 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 17, 19} : Finset ℕ) (w20Kappa 23 ({3} : Finset ℕ)) = ((5760 : ℚ) / 3553) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 17, 19} : Finset ℕ) 23 = ((860 : ℚ) / 10659) := by
      unfold w20Cross2
      rw [show ((({3, 11, 17, 19} : Finset ℕ)) ×ˢ (({3, 11, 17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 17), (3, 19), (11, 17), (11, 19), (17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((5760 : ℚ) / 3553)) + (51 : ℚ) / (10659 : ℚ) ≤
        ∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 3553) - (w20Fprod ({3, 11, 17, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 17, 19} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := ({3} : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 17, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 17, 19} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((5760 : ℚ) / 3553) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 17, 19} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((5760 : ℚ) / 3553) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 10659 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 17, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 17, 19} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 17, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) = 10659 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 4332 ≤ D := by
        have hED0 : w8Cofactor D 19 * 19 ^ D.factorization 19 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 19)
        have hres0 : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 19 ^ 1 ≤ 19 ^ D.factorization 19 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 19 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 19) * 19 ^ 1 ≤ w8Cofactor D 19 * 19 ^ D.factorization 19 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 4332 = (12 * 19) * 19 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hmissD : ∀ r ∈ ({23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({23} : Finset ℕ) ⊆ (∏ r ∈ ({23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({23} : Finset ℕ), r) = 23 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 17, 19} : Finset ℕ) (w20Kappa 23 ({3} : Finset ℕ)) = ((5760 : ℚ) / 3553) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 17, 19} : Finset ℕ) 23 = ((860 : ℚ) / 10659) := by
      unfold w20Cross2
      rw [show ((({3, 11, 17, 19} : Finset ℕ)) ×ˢ (({3, 11, 17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 17), (3, 19), (11, 17), (11, 19), (17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((5760 : ℚ) / 3553)) + (51 : ℚ) / (10659 : ℚ) ≤
        ∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 3553) - (w20Fprod ({3, 11, 17, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 17, 19} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := ({3} : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 17, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 17, 19} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((5760 : ℚ) / 3553) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 17, 19} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((5760 : ℚ) / 3553) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 10659 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 17, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 17, 19} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 17, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) = 10659 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 4332 ≤ D := by
        have hED0 : w8Cofactor D 19 * 19 ^ D.factorization 19 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 19)
        have hres0 : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 19 ^ 1 ≤ 19 ^ D.factorization 19 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 19 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 19) * 19 ^ 1 ≤ w8Cofactor D 19 * 19 ^ D.factorization 19 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 4332 = (12 * 19) * 19 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hmissD : ∀ r ∈ ({23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({23} : Finset ℕ) ⊆ (∏ r ∈ ({23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({23} : Finset ℕ), r) = 23 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 17, 19} : Finset ℕ) (w20Kappa 23 ({3} : Finset ℕ)) = ((5760 : ℚ) / 3553) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 17, 19} : Finset ℕ) 23 = ((860 : ℚ) / 10659) := by
      unfold w20Cross2
      rw [show ((({3, 11, 17, 19} : Finset ℕ)) ×ˢ (({3, 11, 17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 17), (3, 19), (11, 17), (11, 19), (17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((5760 : ℚ) / 3553)) + (51 : ℚ) / (10659 : ℚ) ≤
        ∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 3553) - (w20Fprod ({3, 11, 17, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 17, 19} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := ({3} : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 17, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 17, 19} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((5760 : ℚ) / 3553) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 17, 19} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((5760 : ℚ) / 3553) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 10659 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 17, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 17, 19} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 17, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) = 10659 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 4332 ≤ D := by
        have hED0 : w8Cofactor D 19 * 19 ^ D.factorization 19 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 19)
        have hres0 : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 19 ^ 1 ≤ 19 ^ D.factorization 19 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 19 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 19) * 19 ^ 1 ≤ w8Cofactor D 19 * 19 ^ D.factorization 19 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 4332 = (12 * 19) * 19 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hmissD : ∀ r ∈ ({23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({23} : Finset ℕ) ⊆ (∏ r ∈ ({23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({23} : Finset ℕ), r) = 23 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 17, 19} : Finset ℕ) (w20Kappa 23 ({3} : Finset ℕ)) = ((5760 : ℚ) / 3553) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 17, 19} : Finset ℕ) 23 = ((860 : ℚ) / 10659) := by
      unfold w20Cross2
      rw [show ((({3, 11, 17, 19} : Finset ℕ)) ×ˢ (({3, 11, 17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 17), (3, 19), (11, 17), (11, 19), (17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((5760 : ℚ) / 3553)) + (51 : ℚ) / (10659 : ℚ) ≤
        ∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 3553) - (w20Fprod ({3, 11, 17, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 17, 19} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := ({3} : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 17, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 17, 19} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_nq_1_b2 {a b c d e q D : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({3, 11, 17, 19} : Finset ℕ)) (hb3 : ¬ D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hcopDq : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
  have hDM : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := hcopDq.dvd_of_dvd_mul_right hDdvd
  have hsuppD0 : D.primeFactors = ({3, 11, 17, 19} : Finset ℕ) := hSeq
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((6240 : ℚ) / 3553) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 17, 19} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((6240 : ℚ) / 3553) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 31977 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 17, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 17, 19} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 17, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) = 31977 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 4332 ≤ D := by
        have hED0 : w8Cofactor D 19 * 19 ^ D.factorization 19 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 19)
        have hres0 : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 19 ^ 1 ≤ 19 ^ D.factorization 19 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 19 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 19) * 19 ^ 1 ≤ w8Cofactor D 19 * 19 ^ D.factorization 19 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 4332 = (12 * 19) * 19 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({23} : Finset ℕ) ⊆ (∏ r ∈ ({23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({23} : Finset ℕ), r) = 23 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 17, 19} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((6240 : ℚ) / 3553) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 17, 19} : Finset ℕ) 23 = ((860 : ℚ) / 10659) := by
      unfold w20Cross2
      rw [show ((({3, 11, 17, 19} : Finset ℕ)) ×ˢ (({3, 11, 17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 17), (3, 19), (11, 17), (11, 19), (17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((6240 : ℚ) / 3553)) + (51 : ℚ) / (31977 : ℚ) ≤
        ∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((6240 : ℚ) / 3553) - (w20Fprod ({3, 11, 17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 17, 19} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 17, 19} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((6240 : ℚ) / 3553) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 17, 19} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((6240 : ℚ) / 3553) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 31977 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 17, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 17, 19} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 17, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) = 31977 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 4332 ≤ D := by
        have hED0 : w8Cofactor D 19 * 19 ^ D.factorization 19 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 19)
        have hres0 : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 19 ^ 1 ≤ 19 ^ D.factorization 19 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 19 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 19) * 19 ^ 1 ≤ w8Cofactor D 19 * 19 ^ D.factorization 19 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 4332 = (12 * 19) * 19 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({23} : Finset ℕ) ⊆ (∏ r ∈ ({23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({23} : Finset ℕ), r) = 23 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 17, 19} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((6240 : ℚ) / 3553) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 17, 19} : Finset ℕ) 23 = ((860 : ℚ) / 10659) := by
      unfold w20Cross2
      rw [show ((({3, 11, 17, 19} : Finset ℕ)) ×ˢ (({3, 11, 17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 17), (3, 19), (11, 17), (11, 19), (17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((6240 : ℚ) / 3553)) + (51 : ℚ) / (31977 : ℚ) ≤
        ∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((6240 : ℚ) / 3553) - (w20Fprod ({3, 11, 17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 17, 19} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 17, 19} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((6240 : ℚ) / 3553) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 17, 19} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((6240 : ℚ) / 3553) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 31977 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 17, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 17, 19} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 17, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) = 31977 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 4332 ≤ D := by
        have hED0 : w8Cofactor D 19 * 19 ^ D.factorization 19 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 19)
        have hres0 : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 19 ^ 1 ≤ 19 ^ D.factorization 19 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 19 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 19) * 19 ^ 1 ≤ w8Cofactor D 19 * 19 ^ D.factorization 19 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 4332 = (12 * 19) * 19 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({23} : Finset ℕ) ⊆ (∏ r ∈ ({23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({23} : Finset ℕ), r) = 23 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 17, 19} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((6240 : ℚ) / 3553) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 17, 19} : Finset ℕ) 23 = ((860 : ℚ) / 10659) := by
      unfold w20Cross2
      rw [show ((({3, 11, 17, 19} : Finset ℕ)) ×ˢ (({3, 11, 17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 17), (3, 19), (11, 17), (11, 19), (17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((6240 : ℚ) / 3553)) + (51 : ℚ) / (31977 : ℚ) ≤
        ∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((6240 : ℚ) / 3553) - (w20Fprod ({3, 11, 17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 17, 19} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 17, 19} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((6240 : ℚ) / 3553) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 17, 19} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((6240 : ℚ) / 3553) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 31977 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 17, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 17, 19} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 17, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) = 31977 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 4332 ≤ D := by
        have hED0 : w8Cofactor D 19 * 19 ^ D.factorization 19 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 19)
        have hres0 : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 19 ^ 1 ≤ 19 ^ D.factorization 19 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 19 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 19) * 19 ^ 1 ≤ w8Cofactor D 19 * 19 ^ D.factorization 19 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 4332 = (12 * 19) * 19 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({23} : Finset ℕ) ⊆ (∏ r ∈ ({23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({23} : Finset ℕ), r) = 23 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 17, 19} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((6240 : ℚ) / 3553) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 17, 19} : Finset ℕ) 23 = ((860 : ℚ) / 10659) := by
      unfold w20Cross2
      rw [show ((({3, 11, 17, 19} : Finset ℕ)) ×ˢ (({3, 11, 17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 17), (3, 19), (11, 17), (11, 19), (17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((6240 : ℚ) / 3553)) + (51 : ℚ) / (31977 : ℚ) ≤
        ∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((6240 : ℚ) / 3553) - (w20Fprod ({3, 11, 17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 17, 19} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 17, 19} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_nq_2_b1 {a b c d e q D : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({3, 11, 17, 23} : Finset ℕ)) (hb3 : D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hcopDq : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
  have hDM : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := hcopDq.dvd_of_dvd_mul_right hDdvd
  have hsuppD0 : D.primeFactors = ({3, 11, 17, 23} : Finset ℕ) := hSeq
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((6912 : ℚ) / 4301) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 17, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((6912 : ℚ) / 4301) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 12903 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 17, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 17, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 17, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) = 12903 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hmissD : ∀ r ∈ ({19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({19} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({19} : Finset ℕ) ⊆ (∏ r ∈ ({19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({19} : Finset ℕ), r) = 19 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa 19 ({3} : Finset ℕ)) = ((288 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 17, 23} : Finset ℕ) 19 = ((31 : ℚ) / 561) := by
      unfold w20Cross2
      rw [show ((({3, 11, 17, 23} : Finset ℕ)) ×ˢ (({3, 11, 17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 17), (11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((6912 : ℚ) / 4301)) + (51 : ℚ) / (12903 : ℚ) ≤
        ∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((6912 : ℚ) / 4301) - (w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 17, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := ({3} : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 17, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((6912 : ℚ) / 4301) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 17, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((6912 : ℚ) / 4301) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 12903 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 17, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 17, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 17, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) = 12903 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hmissD : ∀ r ∈ ({19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({19} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({19} : Finset ℕ) ⊆ (∏ r ∈ ({19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({19} : Finset ℕ), r) = 19 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa 19 ({3} : Finset ℕ)) = ((288 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 17, 23} : Finset ℕ) 19 = ((31 : ℚ) / 561) := by
      unfold w20Cross2
      rw [show ((({3, 11, 17, 23} : Finset ℕ)) ×ˢ (({3, 11, 17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 17), (11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((6912 : ℚ) / 4301)) + (51 : ℚ) / (12903 : ℚ) ≤
        ∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((6912 : ℚ) / 4301) - (w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 17, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := ({3} : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 17, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((6912 : ℚ) / 4301) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 17, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((6912 : ℚ) / 4301) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 12903 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 17, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 17, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 17, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) = 12903 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hmissD : ∀ r ∈ ({19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({19} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({19} : Finset ℕ) ⊆ (∏ r ∈ ({19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({19} : Finset ℕ), r) = 19 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa 19 ({3} : Finset ℕ)) = ((288 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 17, 23} : Finset ℕ) 19 = ((31 : ℚ) / 561) := by
      unfold w20Cross2
      rw [show ((({3, 11, 17, 23} : Finset ℕ)) ×ˢ (({3, 11, 17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 17), (11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((6912 : ℚ) / 4301)) + (51 : ℚ) / (12903 : ℚ) ≤
        ∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((6912 : ℚ) / 4301) - (w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 17, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := ({3} : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 17, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((6912 : ℚ) / 4301) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 17, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((6912 : ℚ) / 4301) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 12903 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 17, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 17, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 17, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) = 12903 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hmissD : ∀ r ∈ ({19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({19} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({19} : Finset ℕ) ⊆ (∏ r ∈ ({19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({19} : Finset ℕ), r) = 19 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa 19 ({3} : Finset ℕ)) = ((288 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 17, 23} : Finset ℕ) 19 = ((31 : ℚ) / 561) := by
      unfold w20Cross2
      rw [show ((({3, 11, 17, 23} : Finset ℕ)) ×ˢ (({3, 11, 17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 17), (11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((6912 : ℚ) / 4301)) + (51 : ℚ) / (12903 : ℚ) ≤
        ∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((6912 : ℚ) / 4301) - (w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 17, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := ({3} : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 17, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_nq_2_b2 {a b c d e q D : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({3, 11, 17, 23} : Finset ℕ)) (hb3 : ¬ D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hcopDq : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
  have hDM : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := hcopDq.dvd_of_dvd_mul_right hDdvd
  have hsuppD0 : D.primeFactors = ({3, 11, 17, 23} : Finset ℕ) := hSeq
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((7488 : ℚ) / 4301) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 17, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((7488 : ℚ) / 4301) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 38709 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 17, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 17, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 17, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) = 38709 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({19} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({19} : Finset ℕ) ⊆ (∏ r ∈ ({19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({19} : Finset ℕ), r) = 19 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((312 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 17, 23} : Finset ℕ) 19 = ((31 : ℚ) / 561) := by
      unfold w20Cross2
      rw [show ((({3, 11, 17, 23} : Finset ℕ)) ×ˢ (({3, 11, 17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 17), (11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((7488 : ℚ) / 4301)) + (51 : ℚ) / (38709 : ℚ) ≤
        ∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((7488 : ℚ) / 4301) - (w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 17, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 17, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((7488 : ℚ) / 4301) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 17, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((7488 : ℚ) / 4301) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 38709 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 17, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 17, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 17, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) = 38709 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({19} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({19} : Finset ℕ) ⊆ (∏ r ∈ ({19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({19} : Finset ℕ), r) = 19 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((312 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 17, 23} : Finset ℕ) 19 = ((31 : ℚ) / 561) := by
      unfold w20Cross2
      rw [show ((({3, 11, 17, 23} : Finset ℕ)) ×ˢ (({3, 11, 17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 17), (11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((7488 : ℚ) / 4301)) + (51 : ℚ) / (38709 : ℚ) ≤
        ∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((7488 : ℚ) / 4301) - (w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 17, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 17, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((7488 : ℚ) / 4301) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 17, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((7488 : ℚ) / 4301) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 38709 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 17, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 17, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 17, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) = 38709 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({19} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({19} : Finset ℕ) ⊆ (∏ r ∈ ({19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({19} : Finset ℕ), r) = 19 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((312 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 17, 23} : Finset ℕ) 19 = ((31 : ℚ) / 561) := by
      unfold w20Cross2
      rw [show ((({3, 11, 17, 23} : Finset ℕ)) ×ˢ (({3, 11, 17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 17), (11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((7488 : ℚ) / 4301)) + (51 : ℚ) / (38709 : ℚ) ≤
        ∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((7488 : ℚ) / 4301) - (w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 17, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 17, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((7488 : ℚ) / 4301) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 17, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((7488 : ℚ) / 4301) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 38709 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 17, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 17, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 17, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) = 38709 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({19} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({19} : Finset ℕ) ⊆ (∏ r ∈ ({19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({19} : Finset ℕ), r) = 19 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((312 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 17, 23} : Finset ℕ) 19 = ((31 : ℚ) / 561) := by
      unfold w20Cross2
      rw [show ((({3, 11, 17, 23} : Finset ℕ)) ×ˢ (({3, 11, 17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 17), (11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((7488 : ℚ) / 4301)) + (51 : ℚ) / (38709 : ℚ) ≤
        ∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((7488 : ℚ) / 4301) - (w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 17, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 17, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_nq_3_b1 {a b c d e q D : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({3, 11, 17} : Finset ℕ)) (hb3 : D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hcopDq : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
  have hDM : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := hcopDq.dvd_of_dvd_mul_right hDdvd
  have hsuppD0 : D.primeFactors = ({3, 11, 17} : Finset ℕ) := hSeq
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((288 : ℚ) / 187) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 17} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((288 : ℚ) / 187) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 3468 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 17} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 17} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 17} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else 1) p) = 561 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 3468 ≤ D := by
        have hED0 : w8Cofactor D 17 * 17 ^ D.factorization 17 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 17)
        have hres0 : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 17 ^ 1 ≤ 17 ^ D.factorization 17 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 17 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 17) * 17 ^ 1 ≤ w8Cofactor D 17 * 17 ^ D.factorization 17 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 3468 = (12 * 17) * 17 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hmissD : ∀ r ∈ ({19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({19, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({19, 23} : Finset ℕ) ⊆ (∏ r ∈ ({19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({19, 23} : Finset ℕ), r) = 437 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa 19 ({3} : Finset ℕ)) = ((288 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 17} : Finset ℕ) 19 = ((31 : ℚ) / 561) := by
      unfold w20Cross2
      rw [show ((({3, 11, 17} : Finset ℕ)) ×ˢ (({3, 11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 17), (11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa 23 ({3} : Finset ℕ)) = ((288 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 11, 17} : Finset ℕ) 23 = ((31 : ℚ) / 561) := by
      unfold w20Cross2
      rw [show ((({3, 11, 17} : Finset ℕ)) ×ˢ (({3, 11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 17), (11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((288 : ℚ) / 187)) + (51 : ℚ) / (3468 : ℚ) ≤
        ∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - (w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 17} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := ({3} : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 17} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((288 : ℚ) / 187) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 17} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((288 : ℚ) / 187) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 3468 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 17} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 17} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 17} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else 1) p) = 561 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 3468 ≤ D := by
        have hED0 : w8Cofactor D 17 * 17 ^ D.factorization 17 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 17)
        have hres0 : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 17 ^ 1 ≤ 17 ^ D.factorization 17 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 17 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 17) * 17 ^ 1 ≤ w8Cofactor D 17 * 17 ^ D.factorization 17 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 3468 = (12 * 17) * 17 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hmissD : ∀ r ∈ ({19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({19, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({19, 23} : Finset ℕ) ⊆ (∏ r ∈ ({19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({19, 23} : Finset ℕ), r) = 437 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa 19 ({3} : Finset ℕ)) = ((288 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 17} : Finset ℕ) 19 = ((31 : ℚ) / 561) := by
      unfold w20Cross2
      rw [show ((({3, 11, 17} : Finset ℕ)) ×ˢ (({3, 11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 17), (11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa 23 ({3} : Finset ℕ)) = ((288 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 11, 17} : Finset ℕ) 23 = ((31 : ℚ) / 561) := by
      unfold w20Cross2
      rw [show ((({3, 11, 17} : Finset ℕ)) ×ˢ (({3, 11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 17), (11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((288 : ℚ) / 187)) + (51 : ℚ) / (3468 : ℚ) ≤
        ∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - (w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 17} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := ({3} : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 17} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((288 : ℚ) / 187) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 17} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((288 : ℚ) / 187) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 3468 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 17} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 17} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 17} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else 1) p) = 561 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 3468 ≤ D := by
        have hED0 : w8Cofactor D 17 * 17 ^ D.factorization 17 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 17)
        have hres0 : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 17 ^ 1 ≤ 17 ^ D.factorization 17 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 17 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 17) * 17 ^ 1 ≤ w8Cofactor D 17 * 17 ^ D.factorization 17 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 3468 = (12 * 17) * 17 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hmissD : ∀ r ∈ ({19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({19, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({19, 23} : Finset ℕ) ⊆ (∏ r ∈ ({19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({19, 23} : Finset ℕ), r) = 437 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa 19 ({3} : Finset ℕ)) = ((288 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 17} : Finset ℕ) 19 = ((31 : ℚ) / 561) := by
      unfold w20Cross2
      rw [show ((({3, 11, 17} : Finset ℕ)) ×ˢ (({3, 11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 17), (11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa 23 ({3} : Finset ℕ)) = ((288 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 11, 17} : Finset ℕ) 23 = ((31 : ℚ) / 561) := by
      unfold w20Cross2
      rw [show ((({3, 11, 17} : Finset ℕ)) ×ˢ (({3, 11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 17), (11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((288 : ℚ) / 187)) + (51 : ℚ) / (3468 : ℚ) ≤
        ∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - (w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 17} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := ({3} : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 17} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((288 : ℚ) / 187) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 17} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((288 : ℚ) / 187) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 3468 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 17} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 17} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 17} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else 1) p) = 561 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 3468 ≤ D := by
        have hED0 : w8Cofactor D 17 * 17 ^ D.factorization 17 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 17)
        have hres0 : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 17 ^ 1 ≤ 17 ^ D.factorization 17 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 17 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 17) * 17 ^ 1 ≤ w8Cofactor D 17 * 17 ^ D.factorization 17 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 3468 = (12 * 17) * 17 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hmissD : ∀ r ∈ ({19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({19, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({19, 23} : Finset ℕ) ⊆ (∏ r ∈ ({19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({19, 23} : Finset ℕ), r) = 437 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa 19 ({3} : Finset ℕ)) = ((288 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 17} : Finset ℕ) 19 = ((31 : ℚ) / 561) := by
      unfold w20Cross2
      rw [show ((({3, 11, 17} : Finset ℕ)) ×ˢ (({3, 11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 17), (11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa 23 ({3} : Finset ℕ)) = ((288 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 11, 17} : Finset ℕ) 23 = ((31 : ℚ) / 561) := by
      unfold w20Cross2
      rw [show ((({3, 11, 17} : Finset ℕ)) ×ˢ (({3, 11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 17), (11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((288 : ℚ) / 187)) + (51 : ℚ) / (3468 : ℚ) ≤
        ∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - (w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 17} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := ({3} : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 17} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_nq_3_b2 {a b c d e q D : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({3, 11, 17} : Finset ℕ)) (hb3 : ¬ D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hcopDq : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
  have hDM : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := hcopDq.dvd_of_dvd_mul_right hDdvd
  have hsuppD0 : D.primeFactors = ({3, 11, 17} : Finset ℕ) := hSeq
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((312 : ℚ) / 187) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 17} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((312 : ℚ) / 187) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 3468 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 17} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 17} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 17} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else 1) p) = 1683 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 3468 ≤ D := by
        have hED0 : w8Cofactor D 17 * 17 ^ D.factorization 17 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 17)
        have hres0 : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 17 ^ 1 ≤ 17 ^ D.factorization 17 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 17 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 17) * 17 ^ 1 ≤ w8Cofactor D 17 * 17 ^ D.factorization 17 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 3468 = (12 * 17) * 17 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({19, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({19, 23} : Finset ℕ) ⊆ (∏ r ∈ ({19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({19, 23} : Finset ℕ), r) = 437 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((312 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 17} : Finset ℕ) 19 = ((31 : ℚ) / 561) := by
      unfold w20Cross2
      rw [show ((({3, 11, 17} : Finset ℕ)) ×ˢ (({3, 11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 17), (11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((312 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 11, 17} : Finset ℕ) 23 = ((31 : ℚ) / 561) := by
      unfold w20Cross2
      rw [show ((({3, 11, 17} : Finset ℕ)) ×ˢ (({3, 11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 17), (11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((312 : ℚ) / 187)) + (51 : ℚ) / (3468 : ℚ) ≤
        ∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - (w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 17} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 17} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((312 : ℚ) / 187) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 17} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((312 : ℚ) / 187) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 3468 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 17} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 17} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 17} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else 1) p) = 1683 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 3468 ≤ D := by
        have hED0 : w8Cofactor D 17 * 17 ^ D.factorization 17 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 17)
        have hres0 : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 17 ^ 1 ≤ 17 ^ D.factorization 17 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 17 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 17) * 17 ^ 1 ≤ w8Cofactor D 17 * 17 ^ D.factorization 17 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 3468 = (12 * 17) * 17 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({19, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({19, 23} : Finset ℕ) ⊆ (∏ r ∈ ({19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({19, 23} : Finset ℕ), r) = 437 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((312 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 17} : Finset ℕ) 19 = ((31 : ℚ) / 561) := by
      unfold w20Cross2
      rw [show ((({3, 11, 17} : Finset ℕ)) ×ˢ (({3, 11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 17), (11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((312 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 11, 17} : Finset ℕ) 23 = ((31 : ℚ) / 561) := by
      unfold w20Cross2
      rw [show ((({3, 11, 17} : Finset ℕ)) ×ˢ (({3, 11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 17), (11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((312 : ℚ) / 187)) + (51 : ℚ) / (3468 : ℚ) ≤
        ∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - (w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 17} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 17} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((312 : ℚ) / 187) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 17} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((312 : ℚ) / 187) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 3468 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 17} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 17} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 17} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else 1) p) = 1683 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 3468 ≤ D := by
        have hED0 : w8Cofactor D 17 * 17 ^ D.factorization 17 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 17)
        have hres0 : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 17 ^ 1 ≤ 17 ^ D.factorization 17 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 17 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 17) * 17 ^ 1 ≤ w8Cofactor D 17 * 17 ^ D.factorization 17 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 3468 = (12 * 17) * 17 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({19, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({19, 23} : Finset ℕ) ⊆ (∏ r ∈ ({19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({19, 23} : Finset ℕ), r) = 437 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((312 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 17} : Finset ℕ) 19 = ((31 : ℚ) / 561) := by
      unfold w20Cross2
      rw [show ((({3, 11, 17} : Finset ℕ)) ×ˢ (({3, 11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 17), (11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((312 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 11, 17} : Finset ℕ) 23 = ((31 : ℚ) / 561) := by
      unfold w20Cross2
      rw [show ((({3, 11, 17} : Finset ℕ)) ×ˢ (({3, 11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 17), (11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((312 : ℚ) / 187)) + (51 : ℚ) / (3468 : ℚ) ≤
        ∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - (w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 17} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 17} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((312 : ℚ) / 187) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 17} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((312 : ℚ) / 187) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 3468 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 17} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 17} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 17} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else 1) p) = 1683 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 3468 ≤ D := by
        have hED0 : w8Cofactor D 17 * 17 ^ D.factorization 17 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 17)
        have hres0 : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 17 ^ 1 ≤ 17 ^ D.factorization 17 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 17 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 17) * 17 ^ 1 ≤ w8Cofactor D 17 * 17 ^ D.factorization 17 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 3468 = (12 * 17) * 17 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({19, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({19, 23} : Finset ℕ) ⊆ (∏ r ∈ ({19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({19, 23} : Finset ℕ), r) = 437 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((312 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 17} : Finset ℕ) 19 = ((31 : ℚ) / 561) := by
      unfold w20Cross2
      rw [show ((({3, 11, 17} : Finset ℕ)) ×ˢ (({3, 11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 17), (11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((312 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 11, 17} : Finset ℕ) 23 = ((31 : ℚ) / 561) := by
      unfold w20Cross2
      rw [show ((({3, 11, 17} : Finset ℕ)) ×ˢ (({3, 11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 17), (11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((312 : ℚ) / 187)) + (51 : ℚ) / (3468 : ℚ) ≤
        ∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - (w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 17} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 17} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_nq_4_b1 {a b c d e q D : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({3, 11, 19, 23} : Finset ℕ)) (hb3 : D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hcopDq : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
  have hDM : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := hcopDq.dvd_of_dvd_mul_right hDdvd
  have hsuppD0 : D.primeFactors = ({3, 11, 19, 23} : Finset ℕ) := hSeq
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((7680 : ℚ) / 4807) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((7680 : ℚ) / 4807) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 14421 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 14421 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hmissD : ∀ r ∈ ({17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({17} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({17} : Finset ℕ) ⊆ (∏ r ∈ ({17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17} : Finset ℕ), r) = 17 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa 17 ({3} : Finset ℕ)) = ((16 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 19, 23} : Finset ℕ) 17 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11, 19, 23} : Finset ℕ)) ×ˢ (({3, 11, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((7680 : ℚ) / 4807)) + (51 : ℚ) / (14421 : ℚ) ≤
        ∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((7680 : ℚ) / 4807) - (w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 19, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := ({3} : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 19, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((7680 : ℚ) / 4807) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((7680 : ℚ) / 4807) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 14421 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 14421 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hmissD : ∀ r ∈ ({17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({17} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({17} : Finset ℕ) ⊆ (∏ r ∈ ({17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17} : Finset ℕ), r) = 17 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa 17 ({3} : Finset ℕ)) = ((16 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 19, 23} : Finset ℕ) 17 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11, 19, 23} : Finset ℕ)) ×ˢ (({3, 11, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((7680 : ℚ) / 4807)) + (51 : ℚ) / (14421 : ℚ) ≤
        ∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((7680 : ℚ) / 4807) - (w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 19, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := ({3} : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 19, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((7680 : ℚ) / 4807) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((7680 : ℚ) / 4807) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 14421 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 14421 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hmissD : ∀ r ∈ ({17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({17} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({17} : Finset ℕ) ⊆ (∏ r ∈ ({17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17} : Finset ℕ), r) = 17 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa 17 ({3} : Finset ℕ)) = ((16 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 19, 23} : Finset ℕ) 17 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11, 19, 23} : Finset ℕ)) ×ˢ (({3, 11, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((7680 : ℚ) / 4807)) + (51 : ℚ) / (14421 : ℚ) ≤
        ∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((7680 : ℚ) / 4807) - (w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 19, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := ({3} : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 19, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((7680 : ℚ) / 4807) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((7680 : ℚ) / 4807) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 14421 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 14421 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hmissD : ∀ r ∈ ({17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({17} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({17} : Finset ℕ) ⊆ (∏ r ∈ ({17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17} : Finset ℕ), r) = 17 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa 17 ({3} : Finset ℕ)) = ((16 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 19, 23} : Finset ℕ) 17 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11, 19, 23} : Finset ℕ)) ×ˢ (({3, 11, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((7680 : ℚ) / 4807)) + (51 : ℚ) / (14421 : ℚ) ≤
        ∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((7680 : ℚ) / 4807) - (w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 19, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := ({3} : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 19, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_nq_4_b2 {a b c d e q D : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({3, 11, 19, 23} : Finset ℕ)) (hb3 : ¬ D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hcopDq : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
  have hDM : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := hcopDq.dvd_of_dvd_mul_right hDdvd
  have hsuppD0 : D.primeFactors = ({3, 11, 19, 23} : Finset ℕ) := hSeq
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((8320 : ℚ) / 4807) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((8320 : ℚ) / 4807) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 43263 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 43263 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({17} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({17} : Finset ℕ) ⊆ (∏ r ∈ ({17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17} : Finset ℕ), r) = 17 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = ((52 : ℚ) / 33) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 19, 23} : Finset ℕ) 17 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11, 19, 23} : Finset ℕ)) ×ˢ (({3, 11, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((8320 : ℚ) / 4807)) + (51 : ℚ) / (43263 : ℚ) ≤
        ∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((8320 : ℚ) / 4807) - (w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 19, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 19, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((8320 : ℚ) / 4807) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((8320 : ℚ) / 4807) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 43263 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 43263 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({17} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({17} : Finset ℕ) ⊆ (∏ r ∈ ({17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17} : Finset ℕ), r) = 17 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = ((52 : ℚ) / 33) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 19, 23} : Finset ℕ) 17 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11, 19, 23} : Finset ℕ)) ×ˢ (({3, 11, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((8320 : ℚ) / 4807)) + (51 : ℚ) / (43263 : ℚ) ≤
        ∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((8320 : ℚ) / 4807) - (w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 19, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 19, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((8320 : ℚ) / 4807) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((8320 : ℚ) / 4807) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 43263 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 43263 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({17} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({17} : Finset ℕ) ⊆ (∏ r ∈ ({17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17} : Finset ℕ), r) = 17 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = ((52 : ℚ) / 33) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 19, 23} : Finset ℕ) 17 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11, 19, 23} : Finset ℕ)) ×ˢ (({3, 11, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((8320 : ℚ) / 4807)) + (51 : ℚ) / (43263 : ℚ) ≤
        ∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((8320 : ℚ) / 4807) - (w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 19, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 19, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((8320 : ℚ) / 4807) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((8320 : ℚ) / 4807) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 43263 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 43263 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({17} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({17} : Finset ℕ) ⊆ (∏ r ∈ ({17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17} : Finset ℕ), r) = 17 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = ((52 : ℚ) / 33) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 19, 23} : Finset ℕ) 17 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11, 19, 23} : Finset ℕ)) ×ˢ (({3, 11, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((8320 : ℚ) / 4807)) + (51 : ℚ) / (43263 : ℚ) ≤
        ∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((8320 : ℚ) / 4807) - (w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 19, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 19, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_nq_5_b1 {a b c d e q D : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({3, 11, 19} : Finset ℕ)) (hb3 : D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hcopDq : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
  have hDM : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := hcopDq.dvd_of_dvd_mul_right hDdvd
  have hsuppD0 : D.primeFactors = ({3, 11, 19} : Finset ℕ) := hSeq
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((320 : ℚ) / 209) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 19} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((320 : ℚ) / 209) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 4332 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 19} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else 1) p) = 627 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 4332 ≤ D := by
        have hED0 : w8Cofactor D 19 * 19 ^ D.factorization 19 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 19)
        have hres0 : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 19 ^ 1 ≤ 19 ^ D.factorization 19 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 19 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 19) * 19 ^ 1 ≤ w8Cofactor D 19 * 19 ^ D.factorization 19 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 4332 = (12 * 19) * 19 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hmissD : ∀ r ∈ ({17, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({17, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({17, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({17, 23} : Finset ℕ) ⊆ (∏ r ∈ ({17, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17, 23} : Finset ℕ), r) = 391 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa 17 ({3} : Finset ℕ)) = ((16 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 19} : Finset ℕ) 17 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11, 19} : Finset ℕ)) ×ˢ (({3, 11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa 23 ({3} : Finset ℕ)) = ((320 : ℚ) / 209) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 11, 19} : Finset ℕ) 23 = ((1 : ℚ) / 19) := by
      unfold w20Cross2
      rw [show ((({3, 11, 19} : Finset ℕ)) ×ˢ (({3, 11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 19), (11, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((320 : ℚ) / 209)) + (51 : ℚ) / (4332 : ℚ) ≤
        ∑ s ∈ ({17, 23} : Finset ℕ), (s : ℚ) * (((320 : ℚ) / 209) - (w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 19} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := ({3} : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 19} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((320 : ℚ) / 209) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 19} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((320 : ℚ) / 209) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 4332 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 19} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else 1) p) = 627 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 4332 ≤ D := by
        have hED0 : w8Cofactor D 19 * 19 ^ D.factorization 19 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 19)
        have hres0 : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 19 ^ 1 ≤ 19 ^ D.factorization 19 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 19 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 19) * 19 ^ 1 ≤ w8Cofactor D 19 * 19 ^ D.factorization 19 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 4332 = (12 * 19) * 19 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hmissD : ∀ r ∈ ({17, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({17, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({17, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({17, 23} : Finset ℕ) ⊆ (∏ r ∈ ({17, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17, 23} : Finset ℕ), r) = 391 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa 17 ({3} : Finset ℕ)) = ((16 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 19} : Finset ℕ) 17 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11, 19} : Finset ℕ)) ×ˢ (({3, 11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa 23 ({3} : Finset ℕ)) = ((320 : ℚ) / 209) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 11, 19} : Finset ℕ) 23 = ((1 : ℚ) / 19) := by
      unfold w20Cross2
      rw [show ((({3, 11, 19} : Finset ℕ)) ×ˢ (({3, 11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 19), (11, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((320 : ℚ) / 209)) + (51 : ℚ) / (4332 : ℚ) ≤
        ∑ s ∈ ({17, 23} : Finset ℕ), (s : ℚ) * (((320 : ℚ) / 209) - (w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 19} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := ({3} : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 19} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((320 : ℚ) / 209) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 19} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((320 : ℚ) / 209) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 4332 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 19} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else 1) p) = 627 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 4332 ≤ D := by
        have hED0 : w8Cofactor D 19 * 19 ^ D.factorization 19 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 19)
        have hres0 : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 19 ^ 1 ≤ 19 ^ D.factorization 19 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 19 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 19) * 19 ^ 1 ≤ w8Cofactor D 19 * 19 ^ D.factorization 19 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 4332 = (12 * 19) * 19 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hmissD : ∀ r ∈ ({17, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({17, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({17, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({17, 23} : Finset ℕ) ⊆ (∏ r ∈ ({17, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17, 23} : Finset ℕ), r) = 391 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa 17 ({3} : Finset ℕ)) = ((16 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 19} : Finset ℕ) 17 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11, 19} : Finset ℕ)) ×ˢ (({3, 11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa 23 ({3} : Finset ℕ)) = ((320 : ℚ) / 209) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 11, 19} : Finset ℕ) 23 = ((1 : ℚ) / 19) := by
      unfold w20Cross2
      rw [show ((({3, 11, 19} : Finset ℕ)) ×ˢ (({3, 11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 19), (11, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((320 : ℚ) / 209)) + (51 : ℚ) / (4332 : ℚ) ≤
        ∑ s ∈ ({17, 23} : Finset ℕ), (s : ℚ) * (((320 : ℚ) / 209) - (w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 19} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := ({3} : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 19} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((320 : ℚ) / 209) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 19} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((320 : ℚ) / 209) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 4332 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 19} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else 1) p) = 627 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 4332 ≤ D := by
        have hED0 : w8Cofactor D 19 * 19 ^ D.factorization 19 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 19)
        have hres0 : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 19 ^ 1 ≤ 19 ^ D.factorization 19 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 19 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 19) * 19 ^ 1 ≤ w8Cofactor D 19 * 19 ^ D.factorization 19 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 4332 = (12 * 19) * 19 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hmissD : ∀ r ∈ ({17, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({17, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({17, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({17, 23} : Finset ℕ) ⊆ (∏ r ∈ ({17, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17, 23} : Finset ℕ), r) = 391 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa 17 ({3} : Finset ℕ)) = ((16 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 19} : Finset ℕ) 17 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11, 19} : Finset ℕ)) ×ˢ (({3, 11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa 23 ({3} : Finset ℕ)) = ((320 : ℚ) / 209) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 11, 19} : Finset ℕ) 23 = ((1 : ℚ) / 19) := by
      unfold w20Cross2
      rw [show ((({3, 11, 19} : Finset ℕ)) ×ˢ (({3, 11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 19), (11, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((320 : ℚ) / 209)) + (51 : ℚ) / (4332 : ℚ) ≤
        ∑ s ∈ ({17, 23} : Finset ℕ), (s : ℚ) * (((320 : ℚ) / 209) - (w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 19} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := ({3} : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 19} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_nq_5_b2 {a b c d e q D : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({3, 11, 19} : Finset ℕ)) (hb3 : ¬ D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hcopDq : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
  have hDM : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := hcopDq.dvd_of_dvd_mul_right hDdvd
  have hsuppD0 : D.primeFactors = ({3, 11, 19} : Finset ℕ) := hSeq
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((1040 : ℚ) / 627) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 19} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((1040 : ℚ) / 627) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 4332 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 19} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else 1) p) = 1881 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 4332 ≤ D := by
        have hED0 : w8Cofactor D 19 * 19 ^ D.factorization 19 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 19)
        have hres0 : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 19 ^ 1 ≤ 19 ^ D.factorization 19 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 19 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 19) * 19 ^ 1 ≤ w8Cofactor D 19 * 19 ^ D.factorization 19 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 4332 = (12 * 19) * 19 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({17, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({17, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({17, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({17, 23} : Finset ℕ) ⊆ (∏ r ∈ ({17, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17, 23} : Finset ℕ), r) = 391 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = ((52 : ℚ) / 33) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 19} : Finset ℕ) 17 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11, 19} : Finset ℕ)) ×ˢ (({3, 11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((1040 : ℚ) / 627) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 11, 19} : Finset ℕ) 23 = ((1 : ℚ) / 19) := by
      unfold w20Cross2
      rw [show ((({3, 11, 19} : Finset ℕ)) ×ˢ (({3, 11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 19), (11, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((1040 : ℚ) / 627)) + (51 : ℚ) / (4332 : ℚ) ≤
        ∑ s ∈ ({17, 23} : Finset ℕ), (s : ℚ) * (((1040 : ℚ) / 627) - (w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 19} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 19} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((1040 : ℚ) / 627) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 19} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((1040 : ℚ) / 627) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 4332 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 19} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else 1) p) = 1881 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 4332 ≤ D := by
        have hED0 : w8Cofactor D 19 * 19 ^ D.factorization 19 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 19)
        have hres0 : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 19 ^ 1 ≤ 19 ^ D.factorization 19 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 19 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 19) * 19 ^ 1 ≤ w8Cofactor D 19 * 19 ^ D.factorization 19 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 4332 = (12 * 19) * 19 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({17, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({17, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({17, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({17, 23} : Finset ℕ) ⊆ (∏ r ∈ ({17, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17, 23} : Finset ℕ), r) = 391 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = ((52 : ℚ) / 33) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 19} : Finset ℕ) 17 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11, 19} : Finset ℕ)) ×ˢ (({3, 11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((1040 : ℚ) / 627) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 11, 19} : Finset ℕ) 23 = ((1 : ℚ) / 19) := by
      unfold w20Cross2
      rw [show ((({3, 11, 19} : Finset ℕ)) ×ˢ (({3, 11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 19), (11, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((1040 : ℚ) / 627)) + (51 : ℚ) / (4332 : ℚ) ≤
        ∑ s ∈ ({17, 23} : Finset ℕ), (s : ℚ) * (((1040 : ℚ) / 627) - (w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 19} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 19} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((1040 : ℚ) / 627) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 19} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((1040 : ℚ) / 627) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 4332 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 19} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else 1) p) = 1881 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 4332 ≤ D := by
        have hED0 : w8Cofactor D 19 * 19 ^ D.factorization 19 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 19)
        have hres0 : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 19 ^ 1 ≤ 19 ^ D.factorization 19 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 19 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 19) * 19 ^ 1 ≤ w8Cofactor D 19 * 19 ^ D.factorization 19 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 4332 = (12 * 19) * 19 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({17, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({17, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({17, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({17, 23} : Finset ℕ) ⊆ (∏ r ∈ ({17, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17, 23} : Finset ℕ), r) = 391 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = ((52 : ℚ) / 33) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 19} : Finset ℕ) 17 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11, 19} : Finset ℕ)) ×ˢ (({3, 11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((1040 : ℚ) / 627) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 11, 19} : Finset ℕ) 23 = ((1 : ℚ) / 19) := by
      unfold w20Cross2
      rw [show ((({3, 11, 19} : Finset ℕ)) ×ˢ (({3, 11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 19), (11, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((1040 : ℚ) / 627)) + (51 : ℚ) / (4332 : ℚ) ≤
        ∑ s ∈ ({17, 23} : Finset ℕ), (s : ℚ) * (((1040 : ℚ) / 627) - (w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 19} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 19} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((1040 : ℚ) / 627) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 19} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((1040 : ℚ) / 627) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 4332 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 19} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else 1) p) = 1881 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 4332 ≤ D := by
        have hED0 : w8Cofactor D 19 * 19 ^ D.factorization 19 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 19)
        have hres0 : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 19 ^ 1 ≤ 19 ^ D.factorization 19 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 19 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 19) * 19 ^ 1 ≤ w8Cofactor D 19 * 19 ^ D.factorization 19 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 4332 = (12 * 19) * 19 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({17, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({17, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({17, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({17, 23} : Finset ℕ) ⊆ (∏ r ∈ ({17, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17, 23} : Finset ℕ), r) = 391 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = ((52 : ℚ) / 33) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 19} : Finset ℕ) 17 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11, 19} : Finset ℕ)) ×ˢ (({3, 11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((1040 : ℚ) / 627) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 11, 19} : Finset ℕ) 23 = ((1 : ℚ) / 19) := by
      unfold w20Cross2
      rw [show ((({3, 11, 19} : Finset ℕ)) ×ˢ (({3, 11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 19), (11, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((1040 : ℚ) / 627)) + (51 : ℚ) / (4332 : ℚ) ≤
        ∑ s ∈ ({17, 23} : Finset ℕ), (s : ℚ) * (((1040 : ℚ) / 627) - (w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 19} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 19} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_nq_6_b1 {a b c d e q D : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({3, 11, 23} : Finset ℕ)) (hb3 : D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hcopDq : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
  have hDM : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := hcopDq.dvd_of_dvd_mul_right hDdvd
  have hsuppD0 : D.primeFactors = ({3, 11, 23} : Finset ℕ) := hSeq
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((384 : ℚ) / 253) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((384 : ℚ) / 253) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 6348 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 23 then 1 else 1) p) = 759 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hmissD : ∀ r ∈ ({17, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({17, 19} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({17, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({17, 19} : Finset ℕ) ⊆ (∏ r ∈ ({17, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17, 19} : Finset ℕ), r) = 323 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 23} : Finset ℕ) (w20Kappa 17 ({3} : Finset ℕ)) = ((16 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 23} : Finset ℕ) 17 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11, 23} : Finset ℕ)) ×ˢ (({3, 11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 11, 23} : Finset ℕ) (w20Kappa 19 ({3} : Finset ℕ)) = ((16 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 11, 23} : Finset ℕ) 19 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11, 23} : Finset ℕ)) ×ˢ (({3, 11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((384 : ℚ) / 253)) + (51 : ℚ) / (6348 : ℚ) ≤
        ∑ s ∈ ({17, 19} : Finset ℕ), (s : ℚ) * (((384 : ℚ) / 253) - (w20Fprod ({3, 11, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := ({3} : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((384 : ℚ) / 253) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((384 : ℚ) / 253) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 6348 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 23 then 1 else 1) p) = 759 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hmissD : ∀ r ∈ ({17, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({17, 19} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({17, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({17, 19} : Finset ℕ) ⊆ (∏ r ∈ ({17, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17, 19} : Finset ℕ), r) = 323 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 23} : Finset ℕ) (w20Kappa 17 ({3} : Finset ℕ)) = ((16 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 23} : Finset ℕ) 17 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11, 23} : Finset ℕ)) ×ˢ (({3, 11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 11, 23} : Finset ℕ) (w20Kappa 19 ({3} : Finset ℕ)) = ((16 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 11, 23} : Finset ℕ) 19 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11, 23} : Finset ℕ)) ×ˢ (({3, 11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((384 : ℚ) / 253)) + (51 : ℚ) / (6348 : ℚ) ≤
        ∑ s ∈ ({17, 19} : Finset ℕ), (s : ℚ) * (((384 : ℚ) / 253) - (w20Fprod ({3, 11, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := ({3} : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((384 : ℚ) / 253) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((384 : ℚ) / 253) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 6348 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 23 then 1 else 1) p) = 759 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hmissD : ∀ r ∈ ({17, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({17, 19} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({17, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({17, 19} : Finset ℕ) ⊆ (∏ r ∈ ({17, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17, 19} : Finset ℕ), r) = 323 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 23} : Finset ℕ) (w20Kappa 17 ({3} : Finset ℕ)) = ((16 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 23} : Finset ℕ) 17 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11, 23} : Finset ℕ)) ×ˢ (({3, 11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 11, 23} : Finset ℕ) (w20Kappa 19 ({3} : Finset ℕ)) = ((16 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 11, 23} : Finset ℕ) 19 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11, 23} : Finset ℕ)) ×ˢ (({3, 11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((384 : ℚ) / 253)) + (51 : ℚ) / (6348 : ℚ) ≤
        ∑ s ∈ ({17, 19} : Finset ℕ), (s : ℚ) * (((384 : ℚ) / 253) - (w20Fprod ({3, 11, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := ({3} : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((384 : ℚ) / 253) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((384 : ℚ) / 253) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 6348 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 23 then 1 else 1) p) = 759 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hmissD : ∀ r ∈ ({17, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({17, 19} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({17, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({17, 19} : Finset ℕ) ⊆ (∏ r ∈ ({17, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17, 19} : Finset ℕ), r) = 323 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 23} : Finset ℕ) (w20Kappa 17 ({3} : Finset ℕ)) = ((16 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 23} : Finset ℕ) 17 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11, 23} : Finset ℕ)) ×ˢ (({3, 11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 11, 23} : Finset ℕ) (w20Kappa 19 ({3} : Finset ℕ)) = ((16 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 11, 23} : Finset ℕ) 19 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11, 23} : Finset ℕ)) ×ˢ (({3, 11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((384 : ℚ) / 253)) + (51 : ℚ) / (6348 : ℚ) ≤
        ∑ s ∈ ({17, 19} : Finset ℕ), (s : ℚ) * (((384 : ℚ) / 253) - (w20Fprod ({3, 11, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := ({3} : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 11, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_nq_6_b2 {a b c d e q D : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({3, 11, 23} : Finset ℕ)) (hb3 : ¬ D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hcopDq : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
  have hDM : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := hcopDq.dvd_of_dvd_mul_right hDdvd
  have hsuppD0 : D.primeFactors = ({3, 11, 23} : Finset ℕ) := hSeq
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((416 : ℚ) / 253) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((416 : ℚ) / 253) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 6348 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 23 then 1 else 1) p) = 2277 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({17, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({17, 19} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({17, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({17, 19} : Finset ℕ) ⊆ (∏ r ∈ ({17, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17, 19} : Finset ℕ), r) = 323 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 23} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = ((52 : ℚ) / 33) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 23} : Finset ℕ) 17 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11, 23} : Finset ℕ)) ×ˢ (({3, 11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 11, 23} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((52 : ℚ) / 33) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 11, 23} : Finset ℕ) 19 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11, 23} : Finset ℕ)) ×ˢ (({3, 11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((416 : ℚ) / 253)) + (51 : ℚ) / (6348 : ℚ) ≤
        ∑ s ∈ ({17, 19} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 253) - (w20Fprod ({3, 11, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((416 : ℚ) / 253) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((416 : ℚ) / 253) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 6348 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 23 then 1 else 1) p) = 2277 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({17, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({17, 19} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({17, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({17, 19} : Finset ℕ) ⊆ (∏ r ∈ ({17, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17, 19} : Finset ℕ), r) = 323 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 23} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = ((52 : ℚ) / 33) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 23} : Finset ℕ) 17 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11, 23} : Finset ℕ)) ×ˢ (({3, 11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 11, 23} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((52 : ℚ) / 33) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 11, 23} : Finset ℕ) 19 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11, 23} : Finset ℕ)) ×ˢ (({3, 11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((416 : ℚ) / 253)) + (51 : ℚ) / (6348 : ℚ) ≤
        ∑ s ∈ ({17, 19} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 253) - (w20Fprod ({3, 11, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((416 : ℚ) / 253) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((416 : ℚ) / 253) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 6348 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 23 then 1 else 1) p) = 2277 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({17, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({17, 19} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({17, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({17, 19} : Finset ℕ) ⊆ (∏ r ∈ ({17, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17, 19} : Finset ℕ), r) = 323 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 23} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = ((52 : ℚ) / 33) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 23} : Finset ℕ) 17 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11, 23} : Finset ℕ)) ×ˢ (({3, 11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 11, 23} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((52 : ℚ) / 33) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 11, 23} : Finset ℕ) 19 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11, 23} : Finset ℕ)) ×ˢ (({3, 11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((416 : ℚ) / 253)) + (51 : ℚ) / (6348 : ℚ) ≤
        ∑ s ∈ ({17, 19} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 253) - (w20Fprod ({3, 11, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((416 : ℚ) / 253) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((416 : ℚ) / 253) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 6348 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 23 then 1 else 1) p) = 2277 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({17, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({17, 19} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({17, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({17, 19} : Finset ℕ) ⊆ (∏ r ∈ ({17, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17, 19} : Finset ℕ), r) = 323 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11, 23} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = ((52 : ℚ) / 33) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11, 23} : Finset ℕ) 17 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11, 23} : Finset ℕ)) ×ˢ (({3, 11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 11, 23} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((52 : ℚ) / 33) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 11, 23} : Finset ℕ) 19 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11, 23} : Finset ℕ)) ×ˢ (({3, 11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((416 : ℚ) / 253)) + (51 : ℚ) / (6348 : ℚ) ≤
        ∑ s ∈ ({17, 19} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 253) - (w20Fprod ({3, 11, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_nq_7 {a b c d e q D : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({3, 11} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hcopDq : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
  have hDM : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := hcopDq.dvd_of_dvd_mul_right hDdvd
  have hsuppD0 : D.primeFactors = ({3, 11} : Finset ℕ) := hSeq
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 5 else if p = 11 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 5 ≤ D.factorization 3
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 3 ^ D.factorization 3 * 11 ^ D.factorization 11 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 11 = 3 ^ D.factorization 3 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (3 ^ D.factorization 3 * 11 ^ D.factorization 11) = 11 ^ D.factorization 11 * (3 ^ D.factorization 3) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 11 by norm_num))
        have hresb : 12 * 11 ≤ w8Cofactor D 11 :=
          hres 11 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 3 ^ D.factorization 3 ≤ 3 ^ (5 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 11
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 3 ^ D.factorization 3 * 11 ^ D.factorization 11 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 3 = 11 ^ D.factorization 11 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (3 ^ D.factorization 3 * 11 ^ D.factorization 11) = 3 ^ D.factorization 3 * (11 ^ D.factorization 11) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 3 by norm_num))
        have hresb : 12 * 3 ≤ w8Cofactor D 3 :=
          hres 3 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 11 ^ D.factorization 11 ≤ 11 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((48412 : ℚ) / 29403) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 5 else if p = 11 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 5 else if p = 11 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((48412 : ℚ) / 29403) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 29403 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11} : Finset ℕ), p ^ (fun p => if p = 3 then 5 else if p = 11 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11} : Finset ℕ), p ^ (fun p => if p = 3 then 5 else if p = 11 then 2 else 1) p) = 29403 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 15972 ≤ D := by
        have hED0 : w8Cofactor D 11 * 11 ^ D.factorization 11 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 11)
        have hres0 : 12 * 11 ≤ w8Cofactor D 11 :=
          hres 11 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 11 ^ 2 ≤ 11 ^ D.factorization 11 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 11 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 11) * 11 ^ 2 ≤ w8Cofactor D 11 * 11 ^ D.factorization 11 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 15972 = (12 * 11) * 11 ^ 2 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({17, 19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({17, 19, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({17, 19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17, 19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17, 19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({17, 19, 23} : Finset ℕ) ⊆ (∏ r ∈ ({17, 19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17, 19, 23} : Finset ℕ), r) = 7429 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = ((52 : ℚ) / 33) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11} : Finset ℕ) 17 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11} : Finset ℕ)) ×ˢ (({3, 11} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 11} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((52 : ℚ) / 33) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 11} : Finset ℕ) 19 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11} : Finset ℕ)) ×ˢ (({3, 11} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({3, 11} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((52 : ℚ) / 33) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({3, 11} : Finset ℕ) 23 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11} : Finset ℕ)) ×ˢ (({3, 11} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((48412 : ℚ) / 29403)) + (51 : ℚ) / (29403 : ℚ) ≤
        ∑ s ∈ ({17, 19, 23} : Finset ℕ), (s : ℚ) * (((48412 : ℚ) / 29403) - (w20Fprod ({3, 11} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 5 else if p = 11 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 5 ≤ D.factorization 3
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 3 ^ D.factorization 3 * 11 ^ D.factorization 11 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 11 = 3 ^ D.factorization 3 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (3 ^ D.factorization 3 * 11 ^ D.factorization 11) = 11 ^ D.factorization 11 * (3 ^ D.factorization 3) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 11 by norm_num))
        have hresb : 12 * 11 ≤ w8Cofactor D 11 :=
          hres 11 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 3 ^ D.factorization 3 ≤ 3 ^ (5 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 11
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 3 ^ D.factorization 3 * 11 ^ D.factorization 11 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 3 = 11 ^ D.factorization 11 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (3 ^ D.factorization 3 * 11 ^ D.factorization 11) = 3 ^ D.factorization 3 * (11 ^ D.factorization 11) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 3 by norm_num))
        have hresb : 12 * 3 ≤ w8Cofactor D 3 :=
          hres 3 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 11 ^ D.factorization 11 ≤ 11 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((48412 : ℚ) / 29403) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 5 else if p = 11 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 5 else if p = 11 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((48412 : ℚ) / 29403) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 29403 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11} : Finset ℕ), p ^ (fun p => if p = 3 then 5 else if p = 11 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11} : Finset ℕ), p ^ (fun p => if p = 3 then 5 else if p = 11 then 2 else 1) p) = 29403 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 15972 ≤ D := by
        have hED0 : w8Cofactor D 11 * 11 ^ D.factorization 11 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 11)
        have hres0 : 12 * 11 ≤ w8Cofactor D 11 :=
          hres 11 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 11 ^ 2 ≤ 11 ^ D.factorization 11 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 11 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 11) * 11 ^ 2 ≤ w8Cofactor D 11 * 11 ^ D.factorization 11 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 15972 = (12 * 11) * 11 ^ 2 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({17, 19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({17, 19, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({17, 19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17, 19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17, 19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({17, 19, 23} : Finset ℕ) ⊆ (∏ r ∈ ({17, 19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17, 19, 23} : Finset ℕ), r) = 7429 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = ((52 : ℚ) / 33) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11} : Finset ℕ) 17 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11} : Finset ℕ)) ×ˢ (({3, 11} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 11} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((52 : ℚ) / 33) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 11} : Finset ℕ) 19 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11} : Finset ℕ)) ×ˢ (({3, 11} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({3, 11} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((52 : ℚ) / 33) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({3, 11} : Finset ℕ) 23 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11} : Finset ℕ)) ×ˢ (({3, 11} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((48412 : ℚ) / 29403)) + (51 : ℚ) / (29403 : ℚ) ≤
        ∑ s ∈ ({17, 19, 23} : Finset ℕ), (s : ℚ) * (((48412 : ℚ) / 29403) - (w20Fprod ({3, 11} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 5 else if p = 11 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 5 ≤ D.factorization 3
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 3 ^ D.factorization 3 * 11 ^ D.factorization 11 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 11 = 3 ^ D.factorization 3 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (3 ^ D.factorization 3 * 11 ^ D.factorization 11) = 11 ^ D.factorization 11 * (3 ^ D.factorization 3) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 11 by norm_num))
        have hresb : 12 * 11 ≤ w8Cofactor D 11 :=
          hres 11 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 3 ^ D.factorization 3 ≤ 3 ^ (5 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 11
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 3 ^ D.factorization 3 * 11 ^ D.factorization 11 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 3 = 11 ^ D.factorization 11 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (3 ^ D.factorization 3 * 11 ^ D.factorization 11) = 3 ^ D.factorization 3 * (11 ^ D.factorization 11) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 3 by norm_num))
        have hresb : 12 * 3 ≤ w8Cofactor D 3 :=
          hres 3 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 11 ^ D.factorization 11 ≤ 11 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((48412 : ℚ) / 29403) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 5 else if p = 11 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 5 else if p = 11 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((48412 : ℚ) / 29403) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 29403 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11} : Finset ℕ), p ^ (fun p => if p = 3 then 5 else if p = 11 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11} : Finset ℕ), p ^ (fun p => if p = 3 then 5 else if p = 11 then 2 else 1) p) = 29403 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 15972 ≤ D := by
        have hED0 : w8Cofactor D 11 * 11 ^ D.factorization 11 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 11)
        have hres0 : 12 * 11 ≤ w8Cofactor D 11 :=
          hres 11 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 11 ^ 2 ≤ 11 ^ D.factorization 11 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 11 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 11) * 11 ^ 2 ≤ w8Cofactor D 11 * 11 ^ D.factorization 11 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 15972 = (12 * 11) * 11 ^ 2 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({17, 19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({17, 19, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({17, 19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17, 19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17, 19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({17, 19, 23} : Finset ℕ) ⊆ (∏ r ∈ ({17, 19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17, 19, 23} : Finset ℕ), r) = 7429 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = ((52 : ℚ) / 33) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11} : Finset ℕ) 17 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11} : Finset ℕ)) ×ˢ (({3, 11} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 11} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((52 : ℚ) / 33) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 11} : Finset ℕ) 19 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11} : Finset ℕ)) ×ˢ (({3, 11} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({3, 11} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((52 : ℚ) / 33) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({3, 11} : Finset ℕ) 23 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11} : Finset ℕ)) ×ˢ (({3, 11} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((48412 : ℚ) / 29403)) + (51 : ℚ) / (29403 : ℚ) ≤
        ∑ s ∈ ({17, 19, 23} : Finset ℕ), (s : ℚ) * (((48412 : ℚ) / 29403) - (w20Fprod ({3, 11} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 5 else if p = 11 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 5 ≤ D.factorization 3
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 3 ^ D.factorization 3 * 11 ^ D.factorization 11 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 11 = 3 ^ D.factorization 3 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (3 ^ D.factorization 3 * 11 ^ D.factorization 11) = 11 ^ D.factorization 11 * (3 ^ D.factorization 3) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 11 by norm_num))
        have hresb : 12 * 11 ≤ w8Cofactor D 11 :=
          hres 11 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 3 ^ D.factorization 3 ≤ 3 ^ (5 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 11
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 3 ^ D.factorization 3 * 11 ^ D.factorization 11 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 3 = 11 ^ D.factorization 11 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (3 ^ D.factorization 3 * 11 ^ D.factorization 11) = 3 ^ D.factorization 3 * (11 ^ D.factorization 11) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 3 by norm_num))
        have hresb : 12 * 3 ≤ w8Cofactor D 3 :=
          hres 3 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 11 ^ D.factorization 11 ≤ 11 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((48412 : ℚ) / 29403) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 5 else if p = 11 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 11} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 5 else if p = 11 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((48412 : ℚ) / 29403) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 29403 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 11} : Finset ℕ), p ^ (fun p => if p = 3 then 5 else if p = 11 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 11} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 11} : Finset ℕ), p ^ (fun p => if p = 3 then 5 else if p = 11 then 2 else 1) p) = 29403 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 15972 ≤ D := by
        have hED0 : w8Cofactor D 11 * 11 ^ D.factorization 11 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 11)
        have hres0 : 12 * 11 ≤ w8Cofactor D 11 :=
          hres 11 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 11 ^ 2 ≤ 11 ^ D.factorization 11 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 11 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 11) * 11 ^ 2 ≤ w8Cofactor D 11 * 11 ^ D.factorization 11 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 15972 = (12 * 11) * 11 ^ 2 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({17, 19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({17, 19, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({17, 19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17, 19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17, 19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({17, 19, 23} : Finset ℕ) ⊆ (∏ r ∈ ({17, 19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17, 19, 23} : Finset ℕ), r) = 7429 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 11} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = ((52 : ℚ) / 33) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 11} : Finset ℕ) 17 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11} : Finset ℕ)) ×ˢ (({3, 11} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 11} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((52 : ℚ) / 33) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 11} : Finset ℕ) 19 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11} : Finset ℕ)) ×ˢ (({3, 11} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({3, 11} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((52 : ℚ) / 33) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({3, 11} : Finset ℕ) 23 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show ((({3, 11} : Finset ℕ)) ×ˢ (({3, 11} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((48412 : ℚ) / 29403)) + (51 : ℚ) / (29403 : ℚ) ≤
        ∑ s ∈ ({17, 19, 23} : Finset ℕ), (s : ℚ) * (((48412 : ℚ) / 29403) - (w20Fprod ({3, 11} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 11} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 11} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_nq_8_b1 {a b c d e q D : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({3, 17, 19, 23} : Finset ℕ)) (hb3 : D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hcopDq : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
  have hDM : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := hcopDq.dvd_of_dvd_mul_right hDdvd
  have hsuppD0 : D.primeFactors = ({3, 17, 19, 23} : Finset ℕ) := hSeq
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((11520 : ℚ) / 7429) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((11520 : ℚ) / 7429) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 22287 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 17, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 22287 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hmissD : ∀ r ∈ ({11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11} : Finset ℕ) ⊆ (∏ r ∈ ({11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11} : Finset ℕ), r) = 11 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa 11 ({3} : Finset ℕ)) = ((4 : ℚ) / 3) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 17, 19, 23} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 17, 19, 23} : Finset ℕ)) ×ˢ (({3, 17, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((11520 : ℚ) / 7429)) + (51 : ℚ) / (22287 : ℚ) ≤
        ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((11520 : ℚ) / 7429) - (w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 17, 19, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := ({3} : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 17, 19, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((11520 : ℚ) / 7429) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((11520 : ℚ) / 7429) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 22287 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 17, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 22287 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hmissD : ∀ r ∈ ({11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11} : Finset ℕ) ⊆ (∏ r ∈ ({11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11} : Finset ℕ), r) = 11 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa 11 ({3} : Finset ℕ)) = ((4 : ℚ) / 3) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 17, 19, 23} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 17, 19, 23} : Finset ℕ)) ×ˢ (({3, 17, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((11520 : ℚ) / 7429)) + (51 : ℚ) / (22287 : ℚ) ≤
        ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((11520 : ℚ) / 7429) - (w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 17, 19, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := ({3} : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 17, 19, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((11520 : ℚ) / 7429) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((11520 : ℚ) / 7429) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 22287 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 17, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 22287 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hmissD : ∀ r ∈ ({11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11} : Finset ℕ) ⊆ (∏ r ∈ ({11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11} : Finset ℕ), r) = 11 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa 11 ({3} : Finset ℕ)) = ((4 : ℚ) / 3) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 17, 19, 23} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 17, 19, 23} : Finset ℕ)) ×ˢ (({3, 17, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((11520 : ℚ) / 7429)) + (51 : ℚ) / (22287 : ℚ) ≤
        ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((11520 : ℚ) / 7429) - (w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 17, 19, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := ({3} : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 17, 19, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((11520 : ℚ) / 7429) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((11520 : ℚ) / 7429) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 22287 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 17, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 22287 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hmissD : ∀ r ∈ ({11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11} : Finset ℕ) ⊆ (∏ r ∈ ({11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11} : Finset ℕ), r) = 11 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa 11 ({3} : Finset ℕ)) = ((4 : ℚ) / 3) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 17, 19, 23} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 17, 19, 23} : Finset ℕ)) ×ˢ (({3, 17, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((11520 : ℚ) / 7429)) + (51 : ℚ) / (22287 : ℚ) ≤
        ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((11520 : ℚ) / 7429) - (w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 17, 19, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := ({3} : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 17, 19, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_nq_8_b2 {a b c d e q D : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({3, 17, 19, 23} : Finset ℕ)) (hb3 : ¬ D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hcopDq : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
  have hDM : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := hcopDq.dvd_of_dvd_mul_right hDdvd
  have hsuppD0 : D.primeFactors = ({3, 17, 19, 23} : Finset ℕ) := hSeq
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((12480 : ℚ) / 7429) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((12480 : ℚ) / 7429) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 66861 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 17, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 66861 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11} : Finset ℕ) ⊆ (∏ r ∈ ({11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11} : Finset ℕ), r) = 11 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 17, 19, 23} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 17, 19, 23} : Finset ℕ)) ×ˢ (({3, 17, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((12480 : ℚ) / 7429)) + (51 : ℚ) / (66861 : ℚ) ≤
        ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((12480 : ℚ) / 7429) - (w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 17, 19, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 17, 19, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((12480 : ℚ) / 7429) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((12480 : ℚ) / 7429) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 66861 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 17, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 66861 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11} : Finset ℕ) ⊆ (∏ r ∈ ({11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11} : Finset ℕ), r) = 11 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 17, 19, 23} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 17, 19, 23} : Finset ℕ)) ×ˢ (({3, 17, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((12480 : ℚ) / 7429)) + (51 : ℚ) / (66861 : ℚ) ≤
        ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((12480 : ℚ) / 7429) - (w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 17, 19, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 17, 19, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((12480 : ℚ) / 7429) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((12480 : ℚ) / 7429) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 66861 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 17, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 66861 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11} : Finset ℕ) ⊆ (∏ r ∈ ({11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11} : Finset ℕ), r) = 11 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 17, 19, 23} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 17, 19, 23} : Finset ℕ)) ×ˢ (({3, 17, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((12480 : ℚ) / 7429)) + (51 : ℚ) / (66861 : ℚ) ≤
        ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((12480 : ℚ) / 7429) - (w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 17, 19, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 17, 19, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((12480 : ℚ) / 7429) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((12480 : ℚ) / 7429) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 66861 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 17, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 66861 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11} : Finset ℕ) ⊆ (∏ r ∈ ({11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11} : Finset ℕ), r) = 11 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 17, 19, 23} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 17, 19, 23} : Finset ℕ)) ×ˢ (({3, 17, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((12480 : ℚ) / 7429)) + (51 : ℚ) / (66861 : ℚ) ≤
        ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((12480 : ℚ) / 7429) - (w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 17, 19, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 17, 19, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_nq_9_b1 {a b c d e q D : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({3, 17, 19} : Finset ℕ)) (hb3 : D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hcopDq : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
  have hDM : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := hcopDq.dvd_of_dvd_mul_right hDdvd
  have hsuppD0 : D.primeFactors = ({3, 17, 19} : Finset ℕ) := hSeq
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((480 : ℚ) / 323) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 17, 19} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((480 : ℚ) / 323) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 4332 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 17, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 17, 19} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 17, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) = 969 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 4332 ≤ D := by
        have hED0 : w8Cofactor D 19 * 19 ^ D.factorization 19 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 19)
        have hres0 : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 19 ^ 1 ≤ 19 ^ D.factorization 19 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 19 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 19) * 19 ^ 1 ≤ w8Cofactor D 19 * 19 ^ D.factorization 19 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 4332 = (12 * 19) * 19 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hmissD : ∀ r ∈ ({11, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11, 23, 253} : Finset ℕ) ⊆ (∏ r ∈ ({11, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 23} : Finset ℕ), r) = 253 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 17, 19} : Finset ℕ) (w20Kappa 11 ({3} : Finset ℕ)) = ((4 : ℚ) / 3) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 17, 19} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 17, 19} : Finset ℕ)) ×ˢ (({3, 17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 17, 19} : Finset ℕ) (w20Kappa 23 ({3} : Finset ℕ)) = ((480 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 17, 19} : Finset ℕ) 23 = ((13 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show ((({3, 17, 19} : Finset ℕ)) ×ˢ (({3, 17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 17), (3, 19), (17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({3, 17, 19} : Finset ℕ) (w20Kappa 253 ({3} : Finset ℕ)) = ((480 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({3, 17, 19} : Finset ℕ) 253 = ((1 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show ((({3, 17, 19} : Finset ℕ)) ×ˢ (({3, 17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 253 ≤ x.1 * x.2 ∧ x.1 < 253 ∧ x.2 < 253) = {(17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((480 : ℚ) / 323)) + (51 : ℚ) / (4332 : ℚ) ≤
        ∑ s ∈ ({11, 23, 253} : Finset ℕ), (s : ℚ) * (((480 : ℚ) / 323) - (w20Fprod ({3, 17, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 17, 19} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := ({3} : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 17, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 17, 19} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((480 : ℚ) / 323) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 17, 19} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((480 : ℚ) / 323) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 4332 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 17, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 17, 19} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 17, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) = 969 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 4332 ≤ D := by
        have hED0 : w8Cofactor D 19 * 19 ^ D.factorization 19 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 19)
        have hres0 : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 19 ^ 1 ≤ 19 ^ D.factorization 19 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 19 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 19) * 19 ^ 1 ≤ w8Cofactor D 19 * 19 ^ D.factorization 19 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 4332 = (12 * 19) * 19 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hmissD : ∀ r ∈ ({11, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11, 23, 253} : Finset ℕ) ⊆ (∏ r ∈ ({11, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 23} : Finset ℕ), r) = 253 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 17, 19} : Finset ℕ) (w20Kappa 11 ({3} : Finset ℕ)) = ((4 : ℚ) / 3) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 17, 19} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 17, 19} : Finset ℕ)) ×ˢ (({3, 17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 17, 19} : Finset ℕ) (w20Kappa 23 ({3} : Finset ℕ)) = ((480 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 17, 19} : Finset ℕ) 23 = ((13 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show ((({3, 17, 19} : Finset ℕ)) ×ˢ (({3, 17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 17), (3, 19), (17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({3, 17, 19} : Finset ℕ) (w20Kappa 253 ({3} : Finset ℕ)) = ((480 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({3, 17, 19} : Finset ℕ) 253 = ((1 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show ((({3, 17, 19} : Finset ℕ)) ×ˢ (({3, 17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 253 ≤ x.1 * x.2 ∧ x.1 < 253 ∧ x.2 < 253) = {(17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((480 : ℚ) / 323)) + (51 : ℚ) / (4332 : ℚ) ≤
        ∑ s ∈ ({11, 23, 253} : Finset ℕ), (s : ℚ) * (((480 : ℚ) / 323) - (w20Fprod ({3, 17, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 17, 19} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := ({3} : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 17, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 17, 19} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((480 : ℚ) / 323) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 17, 19} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((480 : ℚ) / 323) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 4332 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 17, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 17, 19} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 17, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) = 969 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 4332 ≤ D := by
        have hED0 : w8Cofactor D 19 * 19 ^ D.factorization 19 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 19)
        have hres0 : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 19 ^ 1 ≤ 19 ^ D.factorization 19 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 19 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 19) * 19 ^ 1 ≤ w8Cofactor D 19 * 19 ^ D.factorization 19 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 4332 = (12 * 19) * 19 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hmissD : ∀ r ∈ ({11, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11, 23, 253} : Finset ℕ) ⊆ (∏ r ∈ ({11, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 23} : Finset ℕ), r) = 253 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 17, 19} : Finset ℕ) (w20Kappa 11 ({3} : Finset ℕ)) = ((4 : ℚ) / 3) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 17, 19} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 17, 19} : Finset ℕ)) ×ˢ (({3, 17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 17, 19} : Finset ℕ) (w20Kappa 23 ({3} : Finset ℕ)) = ((480 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 17, 19} : Finset ℕ) 23 = ((13 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show ((({3, 17, 19} : Finset ℕ)) ×ˢ (({3, 17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 17), (3, 19), (17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({3, 17, 19} : Finset ℕ) (w20Kappa 253 ({3} : Finset ℕ)) = ((480 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({3, 17, 19} : Finset ℕ) 253 = ((1 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show ((({3, 17, 19} : Finset ℕ)) ×ˢ (({3, 17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 253 ≤ x.1 * x.2 ∧ x.1 < 253 ∧ x.2 < 253) = {(17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((480 : ℚ) / 323)) + (51 : ℚ) / (4332 : ℚ) ≤
        ∑ s ∈ ({11, 23, 253} : Finset ℕ), (s : ℚ) * (((480 : ℚ) / 323) - (w20Fprod ({3, 17, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 17, 19} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := ({3} : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 17, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 17, 19} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((480 : ℚ) / 323) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 17, 19} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((480 : ℚ) / 323) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 4332 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 17, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 17, 19} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 17, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) = 969 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 4332 ≤ D := by
        have hED0 : w8Cofactor D 19 * 19 ^ D.factorization 19 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 19)
        have hres0 : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 19 ^ 1 ≤ 19 ^ D.factorization 19 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 19 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 19) * 19 ^ 1 ≤ w8Cofactor D 19 * 19 ^ D.factorization 19 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 4332 = (12 * 19) * 19 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hmissD : ∀ r ∈ ({11, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11, 23, 253} : Finset ℕ) ⊆ (∏ r ∈ ({11, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 23} : Finset ℕ), r) = 253 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 17, 19} : Finset ℕ) (w20Kappa 11 ({3} : Finset ℕ)) = ((4 : ℚ) / 3) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 17, 19} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 17, 19} : Finset ℕ)) ×ˢ (({3, 17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 17, 19} : Finset ℕ) (w20Kappa 23 ({3} : Finset ℕ)) = ((480 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 17, 19} : Finset ℕ) 23 = ((13 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show ((({3, 17, 19} : Finset ℕ)) ×ˢ (({3, 17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 17), (3, 19), (17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({3, 17, 19} : Finset ℕ) (w20Kappa 253 ({3} : Finset ℕ)) = ((480 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({3, 17, 19} : Finset ℕ) 253 = ((1 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show ((({3, 17, 19} : Finset ℕ)) ×ˢ (({3, 17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 253 ≤ x.1 * x.2 ∧ x.1 < 253 ∧ x.2 < 253) = {(17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((480 : ℚ) / 323)) + (51 : ℚ) / (4332 : ℚ) ≤
        ∑ s ∈ ({11, 23, 253} : Finset ℕ), (s : ℚ) * (((480 : ℚ) / 323) - (w20Fprod ({3, 17, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 17, 19} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := ({3} : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 17, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 17, 19} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_nq_9_b2 {a b c d e q D : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({3, 17, 19} : Finset ℕ)) (hb3 : ¬ D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hcopDq : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
  have hDM : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := hcopDq.dvd_of_dvd_mul_right hDdvd
  have hsuppD0 : D.primeFactors = ({3, 17, 19} : Finset ℕ) := hSeq
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((520 : ℚ) / 323) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 17, 19} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((520 : ℚ) / 323) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 4332 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 17, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 17, 19} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 17, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else 1) p) = 2907 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 4332 ≤ D := by
        have hED0 : w8Cofactor D 19 * 19 ^ D.factorization 19 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 19)
        have hres0 : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 19 ^ 1 ≤ 19 ^ D.factorization 19 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 19 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 19) * 19 ^ 1 ≤ w8Cofactor D 19 * 19 ^ D.factorization 19 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 4332 = (12 * 19) * 19 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({11, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11, 23} : Finset ℕ) ⊆ (∏ r ∈ ({11, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 23} : Finset ℕ), r) = 253 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 17, 19} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 17, 19} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 17, 19} : Finset ℕ)) ×ˢ (({3, 17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 17, 19} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((520 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 17, 19} : Finset ℕ) 23 = ((13 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show ((({3, 17, 19} : Finset ℕ)) ×ˢ (({3, 17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 17), (3, 19), (17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((520 : ℚ) / 323)) + (51 : ℚ) / (4332 : ℚ) ≤
        ∑ s ∈ ({11, 23} : Finset ℕ), (s : ℚ) * (((520 : ℚ) / 323) - (w20Fprod ({3, 17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 17, 19} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 17, 19} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((520 : ℚ) / 323) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 17, 19} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((520 : ℚ) / 323) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 4332 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 17, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 17, 19} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 17, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else 1) p) = 2907 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 4332 ≤ D := by
        have hED0 : w8Cofactor D 19 * 19 ^ D.factorization 19 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 19)
        have hres0 : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 19 ^ 1 ≤ 19 ^ D.factorization 19 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 19 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 19) * 19 ^ 1 ≤ w8Cofactor D 19 * 19 ^ D.factorization 19 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 4332 = (12 * 19) * 19 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({11, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11, 23} : Finset ℕ) ⊆ (∏ r ∈ ({11, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 23} : Finset ℕ), r) = 253 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 17, 19} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 17, 19} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 17, 19} : Finset ℕ)) ×ˢ (({3, 17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 17, 19} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((520 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 17, 19} : Finset ℕ) 23 = ((13 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show ((({3, 17, 19} : Finset ℕ)) ×ˢ (({3, 17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 17), (3, 19), (17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((520 : ℚ) / 323)) + (51 : ℚ) / (4332 : ℚ) ≤
        ∑ s ∈ ({11, 23} : Finset ℕ), (s : ℚ) * (((520 : ℚ) / 323) - (w20Fprod ({3, 17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 17, 19} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 17, 19} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((520 : ℚ) / 323) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 17, 19} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((520 : ℚ) / 323) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 4332 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 17, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 17, 19} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 17, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else 1) p) = 2907 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 4332 ≤ D := by
        have hED0 : w8Cofactor D 19 * 19 ^ D.factorization 19 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 19)
        have hres0 : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 19 ^ 1 ≤ 19 ^ D.factorization 19 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 19 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 19) * 19 ^ 1 ≤ w8Cofactor D 19 * 19 ^ D.factorization 19 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 4332 = (12 * 19) * 19 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({11, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11, 23} : Finset ℕ) ⊆ (∏ r ∈ ({11, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 23} : Finset ℕ), r) = 253 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 17, 19} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 17, 19} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 17, 19} : Finset ℕ)) ×ˢ (({3, 17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 17, 19} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((520 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 17, 19} : Finset ℕ) 23 = ((13 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show ((({3, 17, 19} : Finset ℕ)) ×ˢ (({3, 17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 17), (3, 19), (17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((520 : ℚ) / 323)) + (51 : ℚ) / (4332 : ℚ) ≤
        ∑ s ∈ ({11, 23} : Finset ℕ), (s : ℚ) * (((520 : ℚ) / 323) - (w20Fprod ({3, 17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 17, 19} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 17, 19} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((520 : ℚ) / 323) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 17, 19} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((520 : ℚ) / 323) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 4332 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 17, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 17, 19} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 17, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else 1) p) = 2907 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 4332 ≤ D := by
        have hED0 : w8Cofactor D 19 * 19 ^ D.factorization 19 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 19)
        have hres0 : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 19 ^ 1 ≤ 19 ^ D.factorization 19 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 19 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 19) * 19 ^ 1 ≤ w8Cofactor D 19 * 19 ^ D.factorization 19 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 4332 = (12 * 19) * 19 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({11, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11, 23} : Finset ℕ) ⊆ (∏ r ∈ ({11, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 23} : Finset ℕ), r) = 253 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 17, 19} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 17, 19} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 17, 19} : Finset ℕ)) ×ˢ (({3, 17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 17, 19} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((520 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 17, 19} : Finset ℕ) 23 = ((13 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show ((({3, 17, 19} : Finset ℕ)) ×ˢ (({3, 17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 17), (3, 19), (17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((520 : ℚ) / 323)) + (51 : ℚ) / (4332 : ℚ) ≤
        ∑ s ∈ ({11, 23} : Finset ℕ), (s : ℚ) * (((520 : ℚ) / 323) - (w20Fprod ({3, 17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 17, 19} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 17, 19} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_nq_10_b1 {a b c d e q D : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({3, 17, 23} : Finset ℕ)) (hb3 : D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hcopDq : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
  have hDM : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := hcopDq.dvd_of_dvd_mul_right hDdvd
  have hsuppD0 : D.primeFactors = ({3, 17, 23} : Finset ℕ) := hSeq
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((576 : ℚ) / 391) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 17, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((576 : ℚ) / 391) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 6348 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 17, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 17, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 17, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) = 1173 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hmissD : ∀ r ∈ ({11, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11, 19} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11, 19, 209} : Finset ℕ) ⊆ (∏ r ∈ ({11, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 19} : Finset ℕ), r) = 209 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 17, 23} : Finset ℕ) (w20Kappa 11 ({3} : Finset ℕ)) = ((4 : ℚ) / 3) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 17, 23} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 17, 23} : Finset ℕ)) ×ˢ (({3, 17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 17, 23} : Finset ℕ) (w20Kappa 19 ({3} : Finset ℕ)) = ((24 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 17, 23} : Finset ℕ) 19 = ((1 : ℚ) / 51) := by
      unfold w20Cross2
      rw [show ((({3, 17, 23} : Finset ℕ)) ×ˢ (({3, 17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({3, 17, 23} : Finset ℕ) (w20Kappa 209 ({3} : Finset ℕ)) = ((576 : ℚ) / 391) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({3, 17, 23} : Finset ℕ) 209 = ((1 : ℚ) / 391) := by
      unfold w20Cross2
      rw [show ((({3, 17, 23} : Finset ℕ)) ×ˢ (({3, 17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 209 ≤ x.1 * x.2 ∧ x.1 < 209 ∧ x.2 < 209) = {(17, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((576 : ℚ) / 391)) + (51 : ℚ) / (6348 : ℚ) ≤
        ∑ s ∈ ({11, 19, 209} : Finset ℕ), (s : ℚ) * (((576 : ℚ) / 391) - (w20Fprod ({3, 17, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 17, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := ({3} : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 17, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 17, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((576 : ℚ) / 391) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 17, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((576 : ℚ) / 391) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 6348 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 17, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 17, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 17, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) = 1173 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hmissD : ∀ r ∈ ({11, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11, 19} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11, 19, 209} : Finset ℕ) ⊆ (∏ r ∈ ({11, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 19} : Finset ℕ), r) = 209 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 17, 23} : Finset ℕ) (w20Kappa 11 ({3} : Finset ℕ)) = ((4 : ℚ) / 3) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 17, 23} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 17, 23} : Finset ℕ)) ×ˢ (({3, 17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 17, 23} : Finset ℕ) (w20Kappa 19 ({3} : Finset ℕ)) = ((24 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 17, 23} : Finset ℕ) 19 = ((1 : ℚ) / 51) := by
      unfold w20Cross2
      rw [show ((({3, 17, 23} : Finset ℕ)) ×ˢ (({3, 17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({3, 17, 23} : Finset ℕ) (w20Kappa 209 ({3} : Finset ℕ)) = ((576 : ℚ) / 391) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({3, 17, 23} : Finset ℕ) 209 = ((1 : ℚ) / 391) := by
      unfold w20Cross2
      rw [show ((({3, 17, 23} : Finset ℕ)) ×ˢ (({3, 17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 209 ≤ x.1 * x.2 ∧ x.1 < 209 ∧ x.2 < 209) = {(17, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((576 : ℚ) / 391)) + (51 : ℚ) / (6348 : ℚ) ≤
        ∑ s ∈ ({11, 19, 209} : Finset ℕ), (s : ℚ) * (((576 : ℚ) / 391) - (w20Fprod ({3, 17, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 17, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := ({3} : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 17, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 17, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((576 : ℚ) / 391) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 17, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((576 : ℚ) / 391) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 6348 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 17, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 17, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 17, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) = 1173 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hmissD : ∀ r ∈ ({11, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11, 19} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11, 19, 209} : Finset ℕ) ⊆ (∏ r ∈ ({11, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 19} : Finset ℕ), r) = 209 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 17, 23} : Finset ℕ) (w20Kappa 11 ({3} : Finset ℕ)) = ((4 : ℚ) / 3) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 17, 23} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 17, 23} : Finset ℕ)) ×ˢ (({3, 17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 17, 23} : Finset ℕ) (w20Kappa 19 ({3} : Finset ℕ)) = ((24 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 17, 23} : Finset ℕ) 19 = ((1 : ℚ) / 51) := by
      unfold w20Cross2
      rw [show ((({3, 17, 23} : Finset ℕ)) ×ˢ (({3, 17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({3, 17, 23} : Finset ℕ) (w20Kappa 209 ({3} : Finset ℕ)) = ((576 : ℚ) / 391) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({3, 17, 23} : Finset ℕ) 209 = ((1 : ℚ) / 391) := by
      unfold w20Cross2
      rw [show ((({3, 17, 23} : Finset ℕ)) ×ˢ (({3, 17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 209 ≤ x.1 * x.2 ∧ x.1 < 209 ∧ x.2 < 209) = {(17, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((576 : ℚ) / 391)) + (51 : ℚ) / (6348 : ℚ) ≤
        ∑ s ∈ ({11, 19, 209} : Finset ℕ), (s : ℚ) * (((576 : ℚ) / 391) - (w20Fprod ({3, 17, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 17, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := ({3} : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 17, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 17, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((576 : ℚ) / 391) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 17, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((576 : ℚ) / 391) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 6348 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 17, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 17, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 17, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) = 1173 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hmissD : ∀ r ∈ ({11, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11, 19} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11, 19, 209} : Finset ℕ) ⊆ (∏ r ∈ ({11, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 19} : Finset ℕ), r) = 209 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 17, 23} : Finset ℕ) (w20Kappa 11 ({3} : Finset ℕ)) = ((4 : ℚ) / 3) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 17, 23} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 17, 23} : Finset ℕ)) ×ˢ (({3, 17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 17, 23} : Finset ℕ) (w20Kappa 19 ({3} : Finset ℕ)) = ((24 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 17, 23} : Finset ℕ) 19 = ((1 : ℚ) / 51) := by
      unfold w20Cross2
      rw [show ((({3, 17, 23} : Finset ℕ)) ×ˢ (({3, 17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({3, 17, 23} : Finset ℕ) (w20Kappa 209 ({3} : Finset ℕ)) = ((576 : ℚ) / 391) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({3, 17, 23} : Finset ℕ) 209 = ((1 : ℚ) / 391) := by
      unfold w20Cross2
      rw [show ((({3, 17, 23} : Finset ℕ)) ×ˢ (({3, 17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 209 ≤ x.1 * x.2 ∧ x.1 < 209 ∧ x.2 < 209) = {(17, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((576 : ℚ) / 391)) + (51 : ℚ) / (6348 : ℚ) ≤
        ∑ s ∈ ({11, 19, 209} : Finset ℕ), (s : ℚ) * (((576 : ℚ) / 391) - (w20Fprod ({3, 17, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 17, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := ({3} : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 17, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 17, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_nq_10_b2 {a b c d e q D : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({3, 17, 23} : Finset ℕ)) (hb3 : ¬ D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hcopDq : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
  have hDM : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := hcopDq.dvd_of_dvd_mul_right hDdvd
  have hsuppD0 : D.primeFactors = ({3, 17, 23} : Finset ℕ) := hSeq
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((624 : ℚ) / 391) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 17, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((624 : ℚ) / 391) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 6348 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 17, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 17, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 17, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 23 then 1 else 1) p) = 3519 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({11, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11, 19} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11, 19} : Finset ℕ) ⊆ (∏ r ∈ ({11, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 19} : Finset ℕ), r) = 209 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 17, 23} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 17, 23} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 17, 23} : Finset ℕ)) ×ˢ (({3, 17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 17, 23} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((26 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 17, 23} : Finset ℕ) 19 = ((1 : ℚ) / 51) := by
      unfold w20Cross2
      rw [show ((({3, 17, 23} : Finset ℕ)) ×ˢ (({3, 17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((624 : ℚ) / 391)) + (51 : ℚ) / (6348 : ℚ) ≤
        ∑ s ∈ ({11, 19} : Finset ℕ), (s : ℚ) * (((624 : ℚ) / 391) - (w20Fprod ({3, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 17, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 17, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((624 : ℚ) / 391) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 17, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((624 : ℚ) / 391) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 6348 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 17, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 17, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 17, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 23 then 1 else 1) p) = 3519 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({11, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11, 19} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11, 19} : Finset ℕ) ⊆ (∏ r ∈ ({11, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 19} : Finset ℕ), r) = 209 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 17, 23} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 17, 23} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 17, 23} : Finset ℕ)) ×ˢ (({3, 17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 17, 23} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((26 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 17, 23} : Finset ℕ) 19 = ((1 : ℚ) / 51) := by
      unfold w20Cross2
      rw [show ((({3, 17, 23} : Finset ℕ)) ×ˢ (({3, 17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((624 : ℚ) / 391)) + (51 : ℚ) / (6348 : ℚ) ≤
        ∑ s ∈ ({11, 19} : Finset ℕ), (s : ℚ) * (((624 : ℚ) / 391) - (w20Fprod ({3, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 17, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 17, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((624 : ℚ) / 391) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 17, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((624 : ℚ) / 391) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 6348 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 17, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 17, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 17, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 23 then 1 else 1) p) = 3519 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({11, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11, 19} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11, 19} : Finset ℕ) ⊆ (∏ r ∈ ({11, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 19} : Finset ℕ), r) = 209 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 17, 23} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 17, 23} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 17, 23} : Finset ℕ)) ×ˢ (({3, 17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 17, 23} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((26 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 17, 23} : Finset ℕ) 19 = ((1 : ℚ) / 51) := by
      unfold w20Cross2
      rw [show ((({3, 17, 23} : Finset ℕ)) ×ˢ (({3, 17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((624 : ℚ) / 391)) + (51 : ℚ) / (6348 : ℚ) ≤
        ∑ s ∈ ({11, 19} : Finset ℕ), (s : ℚ) * (((624 : ℚ) / 391) - (w20Fprod ({3, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 17, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 17, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((624 : ℚ) / 391) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 17, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((624 : ℚ) / 391) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 6348 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 17, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 17, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 17, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 23 then 1 else 1) p) = 3519 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({11, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11, 19} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11, 19} : Finset ℕ) ⊆ (∏ r ∈ ({11, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 19} : Finset ℕ), r) = 209 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 17, 23} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 17, 23} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 17, 23} : Finset ℕ)) ×ˢ (({3, 17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 17, 23} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((26 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 17, 23} : Finset ℕ) 19 = ((1 : ℚ) / 51) := by
      unfold w20Cross2
      rw [show ((({3, 17, 23} : Finset ℕ)) ×ˢ (({3, 17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((624 : ℚ) / 391)) + (51 : ℚ) / (6348 : ℚ) ≤
        ∑ s ∈ ({11, 19} : Finset ℕ), (s : ℚ) * (((624 : ℚ) / 391) - (w20Fprod ({3, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 17, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 17, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_nq_11 {a b c d e q D : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({3, 17} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hcopDq : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
  have hDM : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := hcopDq.dvd_of_dvd_mul_right hDdvd
  have hsuppD0 : D.primeFactors = ({3, 17} : Finset ℕ) := hSeq
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 5 else if p = 17 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 5 ≤ D.factorization 3
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 3 ^ D.factorization 3 * 17 ^ D.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 17 = 3 ^ D.factorization 3 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (3 ^ D.factorization 3 * 17 ^ D.factorization 17) = 17 ^ D.factorization 17 * (3 ^ D.factorization 3) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 17 by norm_num))
        have hresb : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 3 ^ D.factorization 3 ≤ 3 ^ (5 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 17
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 3 ^ D.factorization 3 * 17 ^ D.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 3 = 17 ^ D.factorization 17 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (3 ^ D.factorization 3 * 17 ^ D.factorization 17) = 3 ^ D.factorization 3 * (17 ^ D.factorization 17) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 3 by norm_num))
        have hresb : 12 * 3 ≤ w8Cofactor D 3 :=
          hres 3 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 17 ^ D.factorization 17 ≤ 17 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((111748 : ℚ) / 70227) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 5 else if p = 17 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 17} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 5 else if p = 17 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((111748 : ℚ) / 70227) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 70227 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 17} : Finset ℕ), p ^ (fun p => if p = 3 then 5 else if p = 17 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 17} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 17} : Finset ℕ), p ^ (fun p => if p = 3 then 5 else if p = 17 then 2 else 1) p) = 70227 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 58956 ≤ D := by
        have hED0 : w8Cofactor D 17 * 17 ^ D.factorization 17 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 17)
        have hres0 : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 17 ^ 2 ≤ 17 ^ D.factorization 17 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 17 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 17) * 17 ^ 2 ≤ w8Cofactor D 17 * 17 ^ D.factorization 17 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 58956 = (12 * 17) * 17 ^ 2 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({11, 19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11, 19, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11, 19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11, 19, 23, 209, 253} : Finset ℕ) ⊆ (∏ r ∈ ({11, 19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 19, 23} : Finset ℕ), r) = 4807 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 17} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 17} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 17} : Finset ℕ)) ×ˢ (({3, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 17} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((26 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 17} : Finset ℕ) 19 = ((1 : ℚ) / 51) := by
      unfold w20Cross2
      rw [show ((({3, 17} : Finset ℕ)) ×ˢ (({3, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({3, 17} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((26 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({3, 17} : Finset ℕ) 23 = ((1 : ℚ) / 51) := by
      unfold w20Cross2
      rw [show ((({3, 17} : Finset ℕ)) ×ˢ (({3, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({3, 17} : Finset ℕ) (w20Kappa 209 (∅ : Finset ℕ)) = ((242 : ℚ) / 153) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({3, 17} : Finset ℕ) 209 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 17} : Finset ℕ)) ×ˢ (({3, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 209 ≤ x.1 * x.2 ∧ x.1 < 209 ∧ x.2 < 209) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({3, 17} : Finset ℕ) (w20Kappa 253 (∅ : Finset ℕ)) = ((728 : ℚ) / 459) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({3, 17} : Finset ℕ) 253 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 17} : Finset ℕ)) ×ˢ (({3, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 253 ≤ x.1 * x.2 ∧ x.1 < 253 ∧ x.2 < 253) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((111748 : ℚ) / 70227)) + (51 : ℚ) / (70227 : ℚ) ≤
        ∑ s ∈ ({11, 19, 23, 209, 253} : Finset ℕ), (s : ℚ) * (((111748 : ℚ) / 70227) - (w20Fprod ({3, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 17} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 17} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 5 else if p = 17 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 5 ≤ D.factorization 3
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 3 ^ D.factorization 3 * 17 ^ D.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 17 = 3 ^ D.factorization 3 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (3 ^ D.factorization 3 * 17 ^ D.factorization 17) = 17 ^ D.factorization 17 * (3 ^ D.factorization 3) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 17 by norm_num))
        have hresb : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 3 ^ D.factorization 3 ≤ 3 ^ (5 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 17
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 3 ^ D.factorization 3 * 17 ^ D.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 3 = 17 ^ D.factorization 17 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (3 ^ D.factorization 3 * 17 ^ D.factorization 17) = 3 ^ D.factorization 3 * (17 ^ D.factorization 17) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 3 by norm_num))
        have hresb : 12 * 3 ≤ w8Cofactor D 3 :=
          hres 3 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 17 ^ D.factorization 17 ≤ 17 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((111748 : ℚ) / 70227) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 5 else if p = 17 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 17} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 5 else if p = 17 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((111748 : ℚ) / 70227) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 70227 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 17} : Finset ℕ), p ^ (fun p => if p = 3 then 5 else if p = 17 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 17} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 17} : Finset ℕ), p ^ (fun p => if p = 3 then 5 else if p = 17 then 2 else 1) p) = 70227 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 58956 ≤ D := by
        have hED0 : w8Cofactor D 17 * 17 ^ D.factorization 17 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 17)
        have hres0 : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 17 ^ 2 ≤ 17 ^ D.factorization 17 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 17 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 17) * 17 ^ 2 ≤ w8Cofactor D 17 * 17 ^ D.factorization 17 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 58956 = (12 * 17) * 17 ^ 2 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({11, 19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11, 19, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11, 19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11, 19, 23, 209, 253} : Finset ℕ) ⊆ (∏ r ∈ ({11, 19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 19, 23} : Finset ℕ), r) = 4807 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 17} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 17} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 17} : Finset ℕ)) ×ˢ (({3, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 17} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((26 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 17} : Finset ℕ) 19 = ((1 : ℚ) / 51) := by
      unfold w20Cross2
      rw [show ((({3, 17} : Finset ℕ)) ×ˢ (({3, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({3, 17} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((26 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({3, 17} : Finset ℕ) 23 = ((1 : ℚ) / 51) := by
      unfold w20Cross2
      rw [show ((({3, 17} : Finset ℕ)) ×ˢ (({3, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({3, 17} : Finset ℕ) (w20Kappa 209 (∅ : Finset ℕ)) = ((242 : ℚ) / 153) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({3, 17} : Finset ℕ) 209 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 17} : Finset ℕ)) ×ˢ (({3, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 209 ≤ x.1 * x.2 ∧ x.1 < 209 ∧ x.2 < 209) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({3, 17} : Finset ℕ) (w20Kappa 253 (∅ : Finset ℕ)) = ((728 : ℚ) / 459) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({3, 17} : Finset ℕ) 253 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 17} : Finset ℕ)) ×ˢ (({3, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 253 ≤ x.1 * x.2 ∧ x.1 < 253 ∧ x.2 < 253) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((111748 : ℚ) / 70227)) + (51 : ℚ) / (70227 : ℚ) ≤
        ∑ s ∈ ({11, 19, 23, 209, 253} : Finset ℕ), (s : ℚ) * (((111748 : ℚ) / 70227) - (w20Fprod ({3, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 17} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 17} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 5 else if p = 17 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 5 ≤ D.factorization 3
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 3 ^ D.factorization 3 * 17 ^ D.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 17 = 3 ^ D.factorization 3 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (3 ^ D.factorization 3 * 17 ^ D.factorization 17) = 17 ^ D.factorization 17 * (3 ^ D.factorization 3) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 17 by norm_num))
        have hresb : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 3 ^ D.factorization 3 ≤ 3 ^ (5 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 17
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 3 ^ D.factorization 3 * 17 ^ D.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 3 = 17 ^ D.factorization 17 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (3 ^ D.factorization 3 * 17 ^ D.factorization 17) = 3 ^ D.factorization 3 * (17 ^ D.factorization 17) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 3 by norm_num))
        have hresb : 12 * 3 ≤ w8Cofactor D 3 :=
          hres 3 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 17 ^ D.factorization 17 ≤ 17 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((111748 : ℚ) / 70227) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 5 else if p = 17 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 17} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 5 else if p = 17 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((111748 : ℚ) / 70227) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 70227 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 17} : Finset ℕ), p ^ (fun p => if p = 3 then 5 else if p = 17 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 17} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 17} : Finset ℕ), p ^ (fun p => if p = 3 then 5 else if p = 17 then 2 else 1) p) = 70227 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 58956 ≤ D := by
        have hED0 : w8Cofactor D 17 * 17 ^ D.factorization 17 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 17)
        have hres0 : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 17 ^ 2 ≤ 17 ^ D.factorization 17 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 17 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 17) * 17 ^ 2 ≤ w8Cofactor D 17 * 17 ^ D.factorization 17 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 58956 = (12 * 17) * 17 ^ 2 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({11, 19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11, 19, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11, 19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11, 19, 23, 209, 253} : Finset ℕ) ⊆ (∏ r ∈ ({11, 19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 19, 23} : Finset ℕ), r) = 4807 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 17} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 17} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 17} : Finset ℕ)) ×ˢ (({3, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 17} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((26 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 17} : Finset ℕ) 19 = ((1 : ℚ) / 51) := by
      unfold w20Cross2
      rw [show ((({3, 17} : Finset ℕ)) ×ˢ (({3, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({3, 17} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((26 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({3, 17} : Finset ℕ) 23 = ((1 : ℚ) / 51) := by
      unfold w20Cross2
      rw [show ((({3, 17} : Finset ℕ)) ×ˢ (({3, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({3, 17} : Finset ℕ) (w20Kappa 209 (∅ : Finset ℕ)) = ((242 : ℚ) / 153) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({3, 17} : Finset ℕ) 209 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 17} : Finset ℕ)) ×ˢ (({3, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 209 ≤ x.1 * x.2 ∧ x.1 < 209 ∧ x.2 < 209) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({3, 17} : Finset ℕ) (w20Kappa 253 (∅ : Finset ℕ)) = ((728 : ℚ) / 459) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({3, 17} : Finset ℕ) 253 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 17} : Finset ℕ)) ×ˢ (({3, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 253 ≤ x.1 * x.2 ∧ x.1 < 253 ∧ x.2 < 253) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((111748 : ℚ) / 70227)) + (51 : ℚ) / (70227 : ℚ) ≤
        ∑ s ∈ ({11, 19, 23, 209, 253} : Finset ℕ), (s : ℚ) * (((111748 : ℚ) / 70227) - (w20Fprod ({3, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 17} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 17} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 5 else if p = 17 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 5 ≤ D.factorization 3
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 3 ^ D.factorization 3 * 17 ^ D.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 17 = 3 ^ D.factorization 3 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (3 ^ D.factorization 3 * 17 ^ D.factorization 17) = 17 ^ D.factorization 17 * (3 ^ D.factorization 3) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 17 by norm_num))
        have hresb : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 3 ^ D.factorization 3 ≤ 3 ^ (5 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 17
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 3 ^ D.factorization 3 * 17 ^ D.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 3 = 17 ^ D.factorization 17 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (3 ^ D.factorization 3 * 17 ^ D.factorization 17) = 3 ^ D.factorization 3 * (17 ^ D.factorization 17) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 3 by norm_num))
        have hresb : 12 * 3 ≤ w8Cofactor D 3 :=
          hres 3 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 17 ^ D.factorization 17 ≤ 17 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((111748 : ℚ) / 70227) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 5 else if p = 17 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 17} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 5 else if p = 17 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((111748 : ℚ) / 70227) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 70227 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 17} : Finset ℕ), p ^ (fun p => if p = 3 then 5 else if p = 17 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 17} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 17} : Finset ℕ), p ^ (fun p => if p = 3 then 5 else if p = 17 then 2 else 1) p) = 70227 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 58956 ≤ D := by
        have hED0 : w8Cofactor D 17 * 17 ^ D.factorization 17 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 17)
        have hres0 : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 17 ^ 2 ≤ 17 ^ D.factorization 17 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 17 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 17) * 17 ^ 2 ≤ w8Cofactor D 17 * 17 ^ D.factorization 17 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 58956 = (12 * 17) * 17 ^ 2 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({11, 19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11, 19, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11, 19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11, 19, 23, 209, 253} : Finset ℕ) ⊆ (∏ r ∈ ({11, 19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 19, 23} : Finset ℕ), r) = 4807 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 17} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 17} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 17} : Finset ℕ)) ×ˢ (({3, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 17} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((26 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 17} : Finset ℕ) 19 = ((1 : ℚ) / 51) := by
      unfold w20Cross2
      rw [show ((({3, 17} : Finset ℕ)) ×ˢ (({3, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({3, 17} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((26 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({3, 17} : Finset ℕ) 23 = ((1 : ℚ) / 51) := by
      unfold w20Cross2
      rw [show ((({3, 17} : Finset ℕ)) ×ˢ (({3, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({3, 17} : Finset ℕ) (w20Kappa 209 (∅ : Finset ℕ)) = ((242 : ℚ) / 153) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({3, 17} : Finset ℕ) 209 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 17} : Finset ℕ)) ×ˢ (({3, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 209 ≤ x.1 * x.2 ∧ x.1 < 209 ∧ x.2 < 209) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({3, 17} : Finset ℕ) (w20Kappa 253 (∅ : Finset ℕ)) = ((728 : ℚ) / 459) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({3, 17} : Finset ℕ) 253 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 17} : Finset ℕ)) ×ˢ (({3, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 253 ≤ x.1 * x.2 ∧ x.1 < 253 ∧ x.2 < 253) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((111748 : ℚ) / 70227)) + (51 : ℚ) / (70227 : ℚ) ≤
        ∑ s ∈ ({11, 19, 23, 209, 253} : Finset ℕ), (s : ℚ) * (((111748 : ℚ) / 70227) - (w20Fprod ({3, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 17} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 17} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_nq_12_b1 {a b c d e q D : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({3, 19, 23} : Finset ℕ)) (hb3 : D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hcopDq : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
  have hDM : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := hcopDq.dvd_of_dvd_mul_right hDdvd
  have hsuppD0 : D.primeFactors = ({3, 19, 23} : Finset ℕ) := hSeq
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((640 : ℚ) / 437) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((640 : ℚ) / 437) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 6348 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 1311 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hmissD : ∀ r ∈ ({11, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11, 17} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11, 17, 187} : Finset ℕ) ⊆ (∏ r ∈ ({11, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 17} : Finset ℕ), r) = 187 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 19, 23} : Finset ℕ) (w20Kappa 11 ({3} : Finset ℕ)) = ((4 : ℚ) / 3) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 19, 23} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 19, 23} : Finset ℕ)) ×ˢ (({3, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 19, 23} : Finset ℕ) (w20Kappa 17 ({3} : Finset ℕ)) = ((4 : ℚ) / 3) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 19, 23} : Finset ℕ) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 19, 23} : Finset ℕ)) ×ˢ (({3, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({3, 19, 23} : Finset ℕ) (w20Kappa 187 ({3} : Finset ℕ)) = ((640 : ℚ) / 437) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({3, 19, 23} : Finset ℕ) 187 = ((1 : ℚ) / 437) := by
      unfold w20Cross2
      rw [show ((({3, 19, 23} : Finset ℕ)) ×ˢ (({3, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = {(19, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((640 : ℚ) / 437)) + (51 : ℚ) / (6348 : ℚ) ≤
        ∑ s ∈ ({11, 17, 187} : Finset ℕ), (s : ℚ) * (((640 : ℚ) / 437) - (w20Fprod ({3, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 19, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := ({3} : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 19, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((640 : ℚ) / 437) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((640 : ℚ) / 437) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 6348 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 1311 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hmissD : ∀ r ∈ ({11, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11, 17} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11, 17, 187} : Finset ℕ) ⊆ (∏ r ∈ ({11, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 17} : Finset ℕ), r) = 187 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 19, 23} : Finset ℕ) (w20Kappa 11 ({3} : Finset ℕ)) = ((4 : ℚ) / 3) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 19, 23} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 19, 23} : Finset ℕ)) ×ˢ (({3, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 19, 23} : Finset ℕ) (w20Kappa 17 ({3} : Finset ℕ)) = ((4 : ℚ) / 3) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 19, 23} : Finset ℕ) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 19, 23} : Finset ℕ)) ×ˢ (({3, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({3, 19, 23} : Finset ℕ) (w20Kappa 187 ({3} : Finset ℕ)) = ((640 : ℚ) / 437) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({3, 19, 23} : Finset ℕ) 187 = ((1 : ℚ) / 437) := by
      unfold w20Cross2
      rw [show ((({3, 19, 23} : Finset ℕ)) ×ˢ (({3, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = {(19, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((640 : ℚ) / 437)) + (51 : ℚ) / (6348 : ℚ) ≤
        ∑ s ∈ ({11, 17, 187} : Finset ℕ), (s : ℚ) * (((640 : ℚ) / 437) - (w20Fprod ({3, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 19, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := ({3} : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 19, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((640 : ℚ) / 437) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((640 : ℚ) / 437) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 6348 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 1311 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hmissD : ∀ r ∈ ({11, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11, 17} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11, 17, 187} : Finset ℕ) ⊆ (∏ r ∈ ({11, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 17} : Finset ℕ), r) = 187 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 19, 23} : Finset ℕ) (w20Kappa 11 ({3} : Finset ℕ)) = ((4 : ℚ) / 3) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 19, 23} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 19, 23} : Finset ℕ)) ×ˢ (({3, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 19, 23} : Finset ℕ) (w20Kappa 17 ({3} : Finset ℕ)) = ((4 : ℚ) / 3) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 19, 23} : Finset ℕ) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 19, 23} : Finset ℕ)) ×ˢ (({3, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({3, 19, 23} : Finset ℕ) (w20Kappa 187 ({3} : Finset ℕ)) = ((640 : ℚ) / 437) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({3, 19, 23} : Finset ℕ) 187 = ((1 : ℚ) / 437) := by
      unfold w20Cross2
      rw [show ((({3, 19, 23} : Finset ℕ)) ×ˢ (({3, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = {(19, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((640 : ℚ) / 437)) + (51 : ℚ) / (6348 : ℚ) ≤
        ∑ s ∈ ({11, 17, 187} : Finset ℕ), (s : ℚ) * (((640 : ℚ) / 437) - (w20Fprod ({3, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 19, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := ({3} : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 19, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 3
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((640 : ℚ) / 437) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((640 : ℚ) / 437) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 6348 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 1311 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ ({3} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
    have hmissD : ∀ r ∈ ({11, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11, 17} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11, 17, 187} : Finset ℕ) ⊆ (∏ r ∈ ({11, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 17} : Finset ℕ), r) = 187 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 19, 23} : Finset ℕ) (w20Kappa 11 ({3} : Finset ℕ)) = ((4 : ℚ) / 3) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 19, 23} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 19, 23} : Finset ℕ)) ×ˢ (({3, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 19, 23} : Finset ℕ) (w20Kappa 17 ({3} : Finset ℕ)) = ((4 : ℚ) / 3) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 19, 23} : Finset ℕ) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 19, 23} : Finset ℕ)) ×ˢ (({3, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({3, 19, 23} : Finset ℕ) (w20Kappa 187 ({3} : Finset ℕ)) = ((640 : ℚ) / 437) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({3, 19, 23} : Finset ℕ) 187 = ((1 : ℚ) / 437) := by
      unfold w20Cross2
      rw [show ((({3, 19, 23} : Finset ℕ)) ×ˢ (({3, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = {(19, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((640 : ℚ) / 437)) + (51 : ℚ) / (6348 : ℚ) ≤
        ∑ s ∈ ({11, 17, 187} : Finset ℕ), (s : ℚ) * (((640 : ℚ) / 437) - (w20Fprod ({3, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 19, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := ({3} : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 19, 23} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) - w20Cross2 ({3, 19, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_nq_12_b2 {a b c d e q D : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({3, 19, 23} : Finset ℕ)) (hb3 : ¬ D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hcopDq : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
  have hDM : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := hcopDq.dvd_of_dvd_mul_right hDdvd
  have hsuppD0 : D.primeFactors = ({3, 19, 23} : Finset ℕ) := hSeq
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((2080 : ℚ) / 1311) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((2080 : ℚ) / 1311) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 6348 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 3933 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({11, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11, 17} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11, 17} : Finset ℕ) ⊆ (∏ r ∈ ({11, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 17} : Finset ℕ), r) = 187 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 19, 23} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 19, 23} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 19, 23} : Finset ℕ)) ×ˢ (({3, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 19, 23} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 19, 23} : Finset ℕ) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 19, 23} : Finset ℕ)) ×ˢ (({3, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((2080 : ℚ) / 1311)) + (51 : ℚ) / (6348 : ℚ) ≤
        ∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((2080 : ℚ) / 1311) - (w20Fprod ({3, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 19, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 19, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((2080 : ℚ) / 1311) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((2080 : ℚ) / 1311) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 6348 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 3933 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({11, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11, 17} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11, 17} : Finset ℕ) ⊆ (∏ r ∈ ({11, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 17} : Finset ℕ), r) = 187 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 19, 23} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 19, 23} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 19, 23} : Finset ℕ)) ×ˢ (({3, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 19, 23} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 19, 23} : Finset ℕ) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 19, 23} : Finset ℕ)) ×ˢ (({3, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((2080 : ℚ) / 1311)) + (51 : ℚ) / (6348 : ℚ) ≤
        ∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((2080 : ℚ) / 1311) - (w20Fprod ({3, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 19, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 19, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((2080 : ℚ) / 1311) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((2080 : ℚ) / 1311) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 6348 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 3933 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({11, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11, 17} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11, 17} : Finset ℕ) ⊆ (∏ r ∈ ({11, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 17} : Finset ℕ), r) = 187 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 19, 23} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 19, 23} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 19, 23} : Finset ℕ)) ×ˢ (({3, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 19, 23} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 19, 23} : Finset ℕ) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 19, 23} : Finset ℕ)) ×ˢ (({3, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((2080 : ℚ) / 1311)) + (51 : ℚ) / (6348 : ℚ) ≤
        ∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((2080 : ℚ) / 1311) - (w20Fprod ({3, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 19, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 19, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((2080 : ℚ) / 1311) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((2080 : ℚ) / 1311) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 6348 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 19, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 2 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 3933 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({11, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11, 17} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11, 17} : Finset ℕ) ⊆ (∏ r ∈ ({11, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 17} : Finset ℕ), r) = 187 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 19, 23} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 19, 23} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 19, 23} : Finset ℕ)) ×ˢ (({3, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 19, 23} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 19, 23} : Finset ℕ) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 19, 23} : Finset ℕ)) ×ˢ (({3, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((2080 : ℚ) / 1311)) + (51 : ℚ) / (6348 : ℚ) ≤
        ∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((2080 : ℚ) / 1311) - (w20Fprod ({3, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 19, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 19, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_nq_13 {a b c d e q D : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({3, 19} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hcopDq : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
  have hDM : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := hcopDq.dvd_of_dvd_mul_right hDdvd
  have hsuppD0 : D.primeFactors = ({3, 19} : Finset ℕ) := hSeq
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 5 else if p = 19 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 5 ≤ D.factorization 3
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 3 ^ D.factorization 3 * 19 ^ D.factorization 19 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 19 = 3 ^ D.factorization 3 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (3 ^ D.factorization 3 * 19 ^ D.factorization 19) = 19 ^ D.factorization 19 * (3 ^ D.factorization 3) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 19 by norm_num))
        have hresb : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 3 ^ D.factorization 3 ≤ 3 ^ (5 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 19
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 3 ^ D.factorization 3 * 19 ^ D.factorization 19 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 3 = 19 ^ D.factorization 19 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (3 ^ D.factorization 3 * 19 ^ D.factorization 19) = 3 ^ D.factorization 3 * (19 ^ D.factorization 19) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 3 by norm_num))
        have hresb : 12 * 3 ≤ w8Cofactor D 3 :=
          hres 3 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 19 ^ D.factorization 19 ≤ 19 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((46228 : ℚ) / 29241) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 5 else if p = 19 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 19} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 5 else if p = 19 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((46228 : ℚ) / 29241) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 87723 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 5 else if p = 19 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 19} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 5 else if p = 19 then 2 else 1) p) = 87723 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 82308 ≤ D := by
        have hED0 : w8Cofactor D 19 * 19 ^ D.factorization 19 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 19)
        have hres0 : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 19 ^ 2 ≤ 19 ^ D.factorization 19 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 19 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 19) * 19 ^ 2 ≤ w8Cofactor D 19 * 19 ^ D.factorization 19 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 82308 = (12 * 19) * 19 ^ 2 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({11, 17, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11, 17, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11, 17, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 17, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 17, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11, 17, 23, 187, 253} : Finset ℕ) ⊆ (∏ r ∈ ({11, 17, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 17, 23} : Finset ℕ), r) = 4301 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 19} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 19} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 19} : Finset ℕ)) ×ˢ (({3, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 19} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 19} : Finset ℕ) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 19} : Finset ℕ)) ×ˢ (({3, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({3, 19} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((260 : ℚ) / 171) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({3, 19} : Finset ℕ) 23 = ((1 : ℚ) / 57) := by
      unfold w20Cross2
      rw [show ((({3, 19} : Finset ℕ)) ×ˢ (({3, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({3, 19} : Finset ℕ) (w20Kappa 187 (∅ : Finset ℕ)) = ((2420 : ℚ) / 1539) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({3, 19} : Finset ℕ) 187 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 19} : Finset ℕ)) ×ˢ (({3, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({3, 19} : Finset ℕ) (w20Kappa 253 (∅ : Finset ℕ)) = ((7280 : ℚ) / 4617) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({3, 19} : Finset ℕ) 253 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 19} : Finset ℕ)) ×ˢ (({3, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 253 ≤ x.1 * x.2 ∧ x.1 < 253 ∧ x.2 < 253) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((46228 : ℚ) / 29241)) + (51 : ℚ) / (87723 : ℚ) ≤
        ∑ s ∈ ({11, 17, 23, 187, 253} : Finset ℕ), (s : ℚ) * (((46228 : ℚ) / 29241) - (w20Fprod ({3, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 19} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 19} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 5 else if p = 19 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 5 ≤ D.factorization 3
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 3 ^ D.factorization 3 * 19 ^ D.factorization 19 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 19 = 3 ^ D.factorization 3 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (3 ^ D.factorization 3 * 19 ^ D.factorization 19) = 19 ^ D.factorization 19 * (3 ^ D.factorization 3) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 19 by norm_num))
        have hresb : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 3 ^ D.factorization 3 ≤ 3 ^ (5 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 19
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 3 ^ D.factorization 3 * 19 ^ D.factorization 19 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 3 = 19 ^ D.factorization 19 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (3 ^ D.factorization 3 * 19 ^ D.factorization 19) = 3 ^ D.factorization 3 * (19 ^ D.factorization 19) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 3 by norm_num))
        have hresb : 12 * 3 ≤ w8Cofactor D 3 :=
          hres 3 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 19 ^ D.factorization 19 ≤ 19 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((46228 : ℚ) / 29241) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 5 else if p = 19 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 19} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 5 else if p = 19 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((46228 : ℚ) / 29241) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 87723 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 5 else if p = 19 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 19} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 5 else if p = 19 then 2 else 1) p) = 87723 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 82308 ≤ D := by
        have hED0 : w8Cofactor D 19 * 19 ^ D.factorization 19 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 19)
        have hres0 : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 19 ^ 2 ≤ 19 ^ D.factorization 19 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 19 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 19) * 19 ^ 2 ≤ w8Cofactor D 19 * 19 ^ D.factorization 19 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 82308 = (12 * 19) * 19 ^ 2 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({11, 17, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11, 17, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11, 17, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 17, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 17, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11, 17, 23, 187, 253} : Finset ℕ) ⊆ (∏ r ∈ ({11, 17, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 17, 23} : Finset ℕ), r) = 4301 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 19} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 19} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 19} : Finset ℕ)) ×ˢ (({3, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 19} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 19} : Finset ℕ) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 19} : Finset ℕ)) ×ˢ (({3, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({3, 19} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((260 : ℚ) / 171) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({3, 19} : Finset ℕ) 23 = ((1 : ℚ) / 57) := by
      unfold w20Cross2
      rw [show ((({3, 19} : Finset ℕ)) ×ˢ (({3, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({3, 19} : Finset ℕ) (w20Kappa 187 (∅ : Finset ℕ)) = ((2420 : ℚ) / 1539) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({3, 19} : Finset ℕ) 187 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 19} : Finset ℕ)) ×ˢ (({3, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({3, 19} : Finset ℕ) (w20Kappa 253 (∅ : Finset ℕ)) = ((7280 : ℚ) / 4617) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({3, 19} : Finset ℕ) 253 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 19} : Finset ℕ)) ×ˢ (({3, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 253 ≤ x.1 * x.2 ∧ x.1 < 253 ∧ x.2 < 253) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((46228 : ℚ) / 29241)) + (51 : ℚ) / (87723 : ℚ) ≤
        ∑ s ∈ ({11, 17, 23, 187, 253} : Finset ℕ), (s : ℚ) * (((46228 : ℚ) / 29241) - (w20Fprod ({3, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 19} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 19} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 5 else if p = 19 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 5 ≤ D.factorization 3
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 3 ^ D.factorization 3 * 19 ^ D.factorization 19 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 19 = 3 ^ D.factorization 3 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (3 ^ D.factorization 3 * 19 ^ D.factorization 19) = 19 ^ D.factorization 19 * (3 ^ D.factorization 3) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 19 by norm_num))
        have hresb : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 3 ^ D.factorization 3 ≤ 3 ^ (5 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 19
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 3 ^ D.factorization 3 * 19 ^ D.factorization 19 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 3 = 19 ^ D.factorization 19 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (3 ^ D.factorization 3 * 19 ^ D.factorization 19) = 3 ^ D.factorization 3 * (19 ^ D.factorization 19) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 3 by norm_num))
        have hresb : 12 * 3 ≤ w8Cofactor D 3 :=
          hres 3 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 19 ^ D.factorization 19 ≤ 19 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((46228 : ℚ) / 29241) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 5 else if p = 19 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 19} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 5 else if p = 19 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((46228 : ℚ) / 29241) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 87723 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 5 else if p = 19 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 19} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 5 else if p = 19 then 2 else 1) p) = 87723 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 82308 ≤ D := by
        have hED0 : w8Cofactor D 19 * 19 ^ D.factorization 19 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 19)
        have hres0 : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 19 ^ 2 ≤ 19 ^ D.factorization 19 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 19 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 19) * 19 ^ 2 ≤ w8Cofactor D 19 * 19 ^ D.factorization 19 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 82308 = (12 * 19) * 19 ^ 2 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({11, 17, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11, 17, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11, 17, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 17, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 17, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11, 17, 23, 187, 253} : Finset ℕ) ⊆ (∏ r ∈ ({11, 17, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 17, 23} : Finset ℕ), r) = 4301 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 19} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 19} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 19} : Finset ℕ)) ×ˢ (({3, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 19} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 19} : Finset ℕ) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 19} : Finset ℕ)) ×ˢ (({3, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({3, 19} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((260 : ℚ) / 171) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({3, 19} : Finset ℕ) 23 = ((1 : ℚ) / 57) := by
      unfold w20Cross2
      rw [show ((({3, 19} : Finset ℕ)) ×ˢ (({3, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({3, 19} : Finset ℕ) (w20Kappa 187 (∅ : Finset ℕ)) = ((2420 : ℚ) / 1539) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({3, 19} : Finset ℕ) 187 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 19} : Finset ℕ)) ×ˢ (({3, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({3, 19} : Finset ℕ) (w20Kappa 253 (∅ : Finset ℕ)) = ((7280 : ℚ) / 4617) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({3, 19} : Finset ℕ) 253 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 19} : Finset ℕ)) ×ˢ (({3, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 253 ≤ x.1 * x.2 ∧ x.1 < 253 ∧ x.2 < 253) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((46228 : ℚ) / 29241)) + (51 : ℚ) / (87723 : ℚ) ≤
        ∑ s ∈ ({11, 17, 23, 187, 253} : Finset ℕ), (s : ℚ) * (((46228 : ℚ) / 29241) - (w20Fprod ({3, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 19} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 19} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 5 else if p = 19 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 5 ≤ D.factorization 3
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 3 ^ D.factorization 3 * 19 ^ D.factorization 19 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 19 = 3 ^ D.factorization 3 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (3 ^ D.factorization 3 * 19 ^ D.factorization 19) = 19 ^ D.factorization 19 * (3 ^ D.factorization 3) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 19 by norm_num))
        have hresb : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 3 ^ D.factorization 3 ≤ 3 ^ (5 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 19
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 3 ^ D.factorization 3 * 19 ^ D.factorization 19 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 3 = 19 ^ D.factorization 19 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (3 ^ D.factorization 3 * 19 ^ D.factorization 19) = 3 ^ D.factorization 3 * (19 ^ D.factorization 19) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 3 by norm_num))
        have hresb : 12 * 3 ≤ w8Cofactor D 3 :=
          hres 3 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 19 ^ D.factorization 19 ≤ 19 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((46228 : ℚ) / 29241) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 5 else if p = 19 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 19} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 5 else if p = 19 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((46228 : ℚ) / 29241) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 87723 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 5 else if p = 19 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 19} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 19} : Finset ℕ), p ^ (fun p => if p = 3 then 5 else if p = 19 then 2 else 1) p) = 87723 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 82308 ≤ D := by
        have hED0 : w8Cofactor D 19 * 19 ^ D.factorization 19 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 19)
        have hres0 : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 19 ^ 2 ≤ 19 ^ D.factorization 19 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 19 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 19) * 19 ^ 2 ≤ w8Cofactor D 19 * 19 ^ D.factorization 19 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 82308 = (12 * 19) * 19 ^ 2 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({11, 17, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11, 17, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11, 17, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 17, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 17, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11, 17, 23, 187, 253} : Finset ℕ) ⊆ (∏ r ∈ ({11, 17, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 17, 23} : Finset ℕ), r) = 4301 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 19} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 19} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 19} : Finset ℕ)) ×ˢ (({3, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 19} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 19} : Finset ℕ) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 19} : Finset ℕ)) ×ˢ (({3, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({3, 19} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((260 : ℚ) / 171) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({3, 19} : Finset ℕ) 23 = ((1 : ℚ) / 57) := by
      unfold w20Cross2
      rw [show ((({3, 19} : Finset ℕ)) ×ˢ (({3, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({3, 19} : Finset ℕ) (w20Kappa 187 (∅ : Finset ℕ)) = ((2420 : ℚ) / 1539) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({3, 19} : Finset ℕ) 187 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 19} : Finset ℕ)) ×ˢ (({3, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({3, 19} : Finset ℕ) (w20Kappa 253 (∅ : Finset ℕ)) = ((7280 : ℚ) / 4617) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({3, 19} : Finset ℕ) 253 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 19} : Finset ℕ)) ×ˢ (({3, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 253 ≤ x.1 * x.2 ∧ x.1 < 253 ∧ x.2 < 253) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((46228 : ℚ) / 29241)) + (51 : ℚ) / (87723 : ℚ) ≤
        ∑ s ∈ ({11, 17, 23, 187, 253} : Finset ℕ), (s : ℚ) * (((46228 : ℚ) / 29241) - (w20Fprod ({3, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 19} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 19} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_nq_14 {a b c d e q D : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({3, 23} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hcopDq : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
  have hDM : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := hcopDq.dvd_of_dvd_mul_right hDdvd
  have hsuppD0 : D.primeFactors = ({3, 23} : Finset ℕ) := hSeq
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 6 else if p = 23 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 6 ≤ D.factorization 3
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 3 ^ D.factorization 3 * 23 ^ D.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 23 = 3 ^ D.factorization 3 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (3 ^ D.factorization 3 * 23 ^ D.factorization 23) = 23 ^ D.factorization 23 * (3 ^ D.factorization 3) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 23 by norm_num))
        have hresb : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 3 ^ D.factorization 3 ≤ 3 ^ (6 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 23
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 3 ^ D.factorization 3 * 23 ^ D.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 3 = 23 ^ D.factorization 23 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (3 ^ D.factorization 3 * 23 ^ D.factorization 23) = 3 ^ D.factorization 3 * (23 ^ D.factorization 23) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 3 by norm_num))
        have hresb : 12 * 3 ≤ w8Cofactor D 3 :=
          hres 3 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 23 ^ D.factorization 23 ≤ 23 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((604429 : ℚ) / 385641) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 6 else if p = 23 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 6 else if p = 23 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((604429 : ℚ) / 385641) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 385641 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 6 else if p = 23 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 6 else if p = 23 then 2 else 1) p) = 385641 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 146004 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 2 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 2 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 146004 = (12 * 23) * 23 ^ 2 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({11, 17, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11, 17, 19} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11, 17, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 17, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 17, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11, 17, 19, 187, 209, 323} : Finset ℕ) ⊆ (∏ r ∈ ({11, 17, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 17, 19} : Finset ℕ), r) = 3553 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 23} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 23} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 23} : Finset ℕ)) ×ˢ (({3, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 23} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 23} : Finset ℕ) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 23} : Finset ℕ)) ×ˢ (({3, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({3, 23} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({3, 23} : Finset ℕ) 19 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 23} : Finset ℕ)) ×ˢ (({3, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({3, 23} : Finset ℕ) (w20Kappa 187 (∅ : Finset ℕ)) = ((968 : ℚ) / 621) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({3, 23} : Finset ℕ) 187 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 23} : Finset ℕ)) ×ˢ (({3, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({3, 23} : Finset ℕ) (w20Kappa 209 (∅ : Finset ℕ)) = ((968 : ℚ) / 621) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({3, 23} : Finset ℕ) 209 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 23} : Finset ℕ)) ×ˢ (({3, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 209 ≤ x.1 * x.2 ∧ x.1 < 209 ∧ x.2 < 209) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod ({3, 23} : Finset ℕ) (w20Kappa 323 (∅ : Finset ℕ)) = ((2912 : ℚ) / 1863) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 ({3, 23} : Finset ℕ) 323 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 23} : Finset ℕ)) ×ˢ (({3, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 323 ≤ x.1 * x.2 ∧ x.1 < 323 ∧ x.2 < 323) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((604429 : ℚ) / 385641)) + (51 : ℚ) / (385641 : ℚ) ≤
        ∑ s ∈ ({11, 17, 19, 187, 209, 323} : Finset ℕ), (s : ℚ) * (((604429 : ℚ) / 385641) - (w20Fprod ({3, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 6 else if p = 23 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 6 ≤ D.factorization 3
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 3 ^ D.factorization 3 * 23 ^ D.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 23 = 3 ^ D.factorization 3 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (3 ^ D.factorization 3 * 23 ^ D.factorization 23) = 23 ^ D.factorization 23 * (3 ^ D.factorization 3) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 23 by norm_num))
        have hresb : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 3 ^ D.factorization 3 ≤ 3 ^ (6 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 23
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 3 ^ D.factorization 3 * 23 ^ D.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 3 = 23 ^ D.factorization 23 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (3 ^ D.factorization 3 * 23 ^ D.factorization 23) = 3 ^ D.factorization 3 * (23 ^ D.factorization 23) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 3 by norm_num))
        have hresb : 12 * 3 ≤ w8Cofactor D 3 :=
          hres 3 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 23 ^ D.factorization 23 ≤ 23 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((604429 : ℚ) / 385641) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 6 else if p = 23 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 6 else if p = 23 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((604429 : ℚ) / 385641) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 385641 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 6 else if p = 23 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 6 else if p = 23 then 2 else 1) p) = 385641 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 146004 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 2 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 2 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 146004 = (12 * 23) * 23 ^ 2 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({11, 17, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11, 17, 19} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11, 17, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 17, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 17, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11, 17, 19, 187, 209, 323} : Finset ℕ) ⊆ (∏ r ∈ ({11, 17, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 17, 19} : Finset ℕ), r) = 3553 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 23} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 23} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 23} : Finset ℕ)) ×ˢ (({3, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 23} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 23} : Finset ℕ) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 23} : Finset ℕ)) ×ˢ (({3, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({3, 23} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({3, 23} : Finset ℕ) 19 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 23} : Finset ℕ)) ×ˢ (({3, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({3, 23} : Finset ℕ) (w20Kappa 187 (∅ : Finset ℕ)) = ((968 : ℚ) / 621) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({3, 23} : Finset ℕ) 187 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 23} : Finset ℕ)) ×ˢ (({3, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({3, 23} : Finset ℕ) (w20Kappa 209 (∅ : Finset ℕ)) = ((968 : ℚ) / 621) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({3, 23} : Finset ℕ) 209 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 23} : Finset ℕ)) ×ˢ (({3, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 209 ≤ x.1 * x.2 ∧ x.1 < 209 ∧ x.2 < 209) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod ({3, 23} : Finset ℕ) (w20Kappa 323 (∅ : Finset ℕ)) = ((2912 : ℚ) / 1863) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 ({3, 23} : Finset ℕ) 323 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 23} : Finset ℕ)) ×ˢ (({3, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 323 ≤ x.1 * x.2 ∧ x.1 < 323 ∧ x.2 < 323) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((604429 : ℚ) / 385641)) + (51 : ℚ) / (385641 : ℚ) ≤
        ∑ s ∈ ({11, 17, 19, 187, 209, 323} : Finset ℕ), (s : ℚ) * (((604429 : ℚ) / 385641) - (w20Fprod ({3, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 6 else if p = 23 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 6 ≤ D.factorization 3
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 3 ^ D.factorization 3 * 23 ^ D.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 23 = 3 ^ D.factorization 3 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (3 ^ D.factorization 3 * 23 ^ D.factorization 23) = 23 ^ D.factorization 23 * (3 ^ D.factorization 3) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 23 by norm_num))
        have hresb : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 3 ^ D.factorization 3 ≤ 3 ^ (6 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 23
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 3 ^ D.factorization 3 * 23 ^ D.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 3 = 23 ^ D.factorization 23 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (3 ^ D.factorization 3 * 23 ^ D.factorization 23) = 3 ^ D.factorization 3 * (23 ^ D.factorization 23) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 3 by norm_num))
        have hresb : 12 * 3 ≤ w8Cofactor D 3 :=
          hres 3 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 23 ^ D.factorization 23 ≤ 23 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((604429 : ℚ) / 385641) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 6 else if p = 23 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 6 else if p = 23 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((604429 : ℚ) / 385641) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 385641 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 6 else if p = 23 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 6 else if p = 23 then 2 else 1) p) = 385641 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 146004 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 2 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 2 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 146004 = (12 * 23) * 23 ^ 2 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({11, 17, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11, 17, 19} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11, 17, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 17, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 17, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11, 17, 19, 187, 209, 323} : Finset ℕ) ⊆ (∏ r ∈ ({11, 17, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 17, 19} : Finset ℕ), r) = 3553 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 23} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 23} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 23} : Finset ℕ)) ×ˢ (({3, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 23} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 23} : Finset ℕ) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 23} : Finset ℕ)) ×ˢ (({3, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({3, 23} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({3, 23} : Finset ℕ) 19 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 23} : Finset ℕ)) ×ˢ (({3, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({3, 23} : Finset ℕ) (w20Kappa 187 (∅ : Finset ℕ)) = ((968 : ℚ) / 621) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({3, 23} : Finset ℕ) 187 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 23} : Finset ℕ)) ×ˢ (({3, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({3, 23} : Finset ℕ) (w20Kappa 209 (∅ : Finset ℕ)) = ((968 : ℚ) / 621) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({3, 23} : Finset ℕ) 209 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 23} : Finset ℕ)) ×ˢ (({3, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 209 ≤ x.1 * x.2 ∧ x.1 < 209 ∧ x.2 < 209) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod ({3, 23} : Finset ℕ) (w20Kappa 323 (∅ : Finset ℕ)) = ((2912 : ℚ) / 1863) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 ({3, 23} : Finset ℕ) 323 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 23} : Finset ℕ)) ×ˢ (({3, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 323 ≤ x.1 * x.2 ∧ x.1 < 323 ∧ x.2 < 323) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((604429 : ℚ) / 385641)) + (51 : ℚ) / (385641 : ℚ) ≤
        ∑ s ∈ ({11, 17, 19, 187, 209, 323} : Finset ℕ), (s : ℚ) * (((604429 : ℚ) / 385641) - (w20Fprod ({3, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 6 else if p = 23 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 6 ≤ D.factorization 3
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 3 ^ D.factorization 3 * 23 ^ D.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 23 = 3 ^ D.factorization 3 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (3 ^ D.factorization 3 * 23 ^ D.factorization 23) = 23 ^ D.factorization 23 * (3 ^ D.factorization 3) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 23 by norm_num))
        have hresb : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 3 ^ D.factorization 3 ≤ 3 ^ (6 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 23
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 3 ^ D.factorization 3 * 23 ^ D.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 3 = 23 ^ D.factorization 23 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (3 ^ D.factorization 3 * 23 ^ D.factorization 23) = 3 ^ D.factorization 3 * (23 ^ D.factorization 23) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 3 by norm_num))
        have hresb : 12 * 3 ≤ w8Cofactor D 3 :=
          hres 3 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 23 ^ D.factorization 23 ≤ 23 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((604429 : ℚ) / 385641) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 6 else if p = 23 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({3, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 6 else if p = 23 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((604429 : ℚ) / 385641) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 385641 ≤ D := by
      have hprodle : (∏ p ∈ ({3, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 6 else if p = 23 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({3, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({3, 23} : Finset ℕ), p ^ (fun p => if p = 3 then 6 else if p = 23 then 2 else 1) p) = 385641 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 146004 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 2 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 2 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 146004 = (12 * 23) * 23 ^ 2 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({11, 17, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({11, 17, 19} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({11, 17, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 17, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 17, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({11, 17, 19, 187, 209, 323} : Finset ℕ) ⊆ (∏ r ∈ ({11, 17, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 17, 19} : Finset ℕ), r) = 3553 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({3, 23} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({3, 23} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 23} : Finset ℕ)) ×ˢ (({3, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({3, 23} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({3, 23} : Finset ℕ) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 23} : Finset ℕ)) ×ˢ (({3, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({3, 23} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({3, 23} : Finset ℕ) 19 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 23} : Finset ℕ)) ×ˢ (({3, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({3, 23} : Finset ℕ) (w20Kappa 187 (∅ : Finset ℕ)) = ((968 : ℚ) / 621) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({3, 23} : Finset ℕ) 187 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 23} : Finset ℕ)) ×ˢ (({3, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({3, 23} : Finset ℕ) (w20Kappa 209 (∅ : Finset ℕ)) = ((968 : ℚ) / 621) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({3, 23} : Finset ℕ) 209 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 23} : Finset ℕ)) ×ˢ (({3, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 209 ≤ x.1 * x.2 ∧ x.1 < 209 ∧ x.2 < 209) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod ({3, 23} : Finset ℕ) (w20Kappa 323 (∅ : Finset ℕ)) = ((2912 : ℚ) / 1863) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 ({3, 23} : Finset ℕ) 323 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({3, 23} : Finset ℕ)) ×ˢ (({3, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 323 ≤ x.1 * x.2 ∧ x.1 < 323 ∧ x.2 < 323) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((604429 : ℚ) / 385641)) + (51 : ℚ) / (385641 : ℚ) ≤
        ∑ s ∈ ({11, 17, 19, 187, 209, 323} : Finset ℕ), (s : ℚ) * (((604429 : ℚ) / 385641) - (w20Fprod ({3, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({3, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({3, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_nq_15 {a b c d e q D : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({3} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  exfalso
  have hcof1 : w8Cofactor D 3 = 1 := w20_cofactor_singleton (by omega) hSeq (by norm_num)
  have hle := hres 3 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
  rw [hcof1] at hle
  omega

end Erdos470
