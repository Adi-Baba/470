import Erdos470.StepCost53h0
import Erdos470.StepCost53h2
import Mathlib.Tactic

namespace Erdos470





open Finset

set_option maxHeartbeats 6400000 in
theorem w19gapA_qd_0 {M q D D' : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({3} : Finset ℕ)) (hqmem : q ∈ w12QsA) :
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
  have hsuppD : D.primeFactors = insert q ({3} : Finset ℕ) := by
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
  have hR0val : (7 * 11 * 13 * 17 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((7 * 11 * 13 * 17 : ℕ)).primeFactors = ({7, 11, 13, 17} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 7 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 11 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 13 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 17 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 7, 11, 13, 17, 77, 91, 119, 143, 187, 221, 1001, 1309, 1547, 2431, 17017} ⊆ ((7 * 11 * 13 * 17 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (7 * 11 * 13 * 17 : ℕ) ∣ M / D' := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hD'dvdM) (Nat.pos_of_ne_zero hD'0)).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hD'dvdM]
    show ((7 * 11 * 13 * 17 : ℕ)).factorization p ≤ M.factorization p - D'.factorization p
    by_cases hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((7 * 11 * 13 * 17 : ℕ)).factorization 3 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((7 * 11 * 13 * 17 : ℕ)).factorization 7 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 7 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
        have h3 : 1 ≤ M.factorization 7 := (w20_betaA_min7 hβ)
        omega
      · have h1 : ((7 * 11 * 13 * 17 : ℕ)).factorization 11 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 11 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
        have h3 : 1 ≤ M.factorization 11 := (w20_betaA_min11 hβ)
        omega
      · have h1 : ((7 * 11 * 13 * 17 : ℕ)).factorization 13 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 13 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
        have h3 : 1 ≤ M.factorization 13 := (w20_betaA_min13 hβ)
        omega
      · have h1 : ((7 * 11 * 13 * 17 : ℕ)).factorization 17 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 17 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
        have h3 : 1 ≤ M.factorization 17 := (w20_betaA_min17 hβ)
        omega
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp7 : p ≠ 7 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp13 : p ≠ 13 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((7 * 11 * 13 * 17 : ℕ)).factorization p = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp7, hp11, hp13, hp17]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (7 * 11 * 13 * 17 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((7 * 11 * 13 * 17 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
    rw [hR0pf] at h1
    have h2 : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpD, hDne⟩
    rw [hsuppD] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with h | h <;> first | (subst h; simp at hqPV) | norm_num at h
  have hR0dvdMq : (7 * 11 * 13 * 17 : ℕ) ∣ (M * q) / D := by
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
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  have hpart : ∀ c : ℕ, (∑ e ∈ D.divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
      (∑ e ∈ D.divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) = I D :=
    fun c => w20_sum_inv_split hD0 c
  have hfamQD : (D : ℚ) * (∑ s ∈ ((7 * 11 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi (M * q) (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := (M * q)) (D := D) (R0 := (7 * 11 * 13 * 17 : ℕ)) (X := D) (mul_ne_zero hMne hq.ne_zero) hDne hDdvdMq hR0dvdMq (by norm_num) hdisj
    have h2 : (∑ s ∈ ((7 * 11 * 13 * 17 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((7 * 11 * 13 * 17 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((7 * 11 * 13 * 17 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((7 * 11 * 13 * 17 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((7 * 11 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((7 * 11 * 13 * 17 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) - (D : ℚ) * I D := by
      rw [← hsplit]
      ring
    linarith [h, h4, hσ]
  have hprod' : D' = 3 ^ D'.factorization 3 := by
    have h := Nat.prod_primeFactors_pow_factorization hD'0
    rw [hS', Finset.prod_singleton] at h
    exact h
  have hcof_p : w8Cofactor D 3 = q := by
    unfold w8Cofactor
    nth_rewrite 1 [hDeq]
    rw [hexpD 3 (haqD 3 (by decide))]
    nth_rewrite 1 [hprod']
    rw [mul_comm q _]
    exact Nat.mul_div_cancel_left q (pow_pos (by norm_num) _)
  have hcof_q : w8Cofactor D q = D' := by
    unfold w8Cofactor
    rw [hbq, hDeq]
    simp only [pow_one]
    exact Nat.mul_div_cancel_left D' hq.pos
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso
    have hle := hres 3 (by norm_num) hdvdD3
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 3 (by norm_num) hdvdD3
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 3 (by norm_num) hdvdD3
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 3 (by norm_num) hdvdD3
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 3 (by norm_num) hdvdD3
    rw [hcof_p] at hle
    norm_num at hle
  · have hfL3 : 6 ≤ D'.factorization 3 := by
      have hle := hres 37 hq hdvdq
      rw [hcof_q, hprod'] at hle
      by_contra hc
      have hc1 : D'.factorization 3 ≤ 5 := by omega
      have h4 : 3 ^ D'.factorization 3 ≤ 3 ^ 5 := pow_le_pow_right₀ (by norm_num) hc1
      norm_num at hle h4
      omega
    have htD : (((41534 : ℚ) / 26973) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 37 then 1 else (if p = 3 then 6 else 1))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 37
          exact le_of_eq hbq.symm
        · show (6 : ℕ) ≤ D.factorization 3
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hfL3)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 37 ({3} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 37 then 1 else (if p = 3 then 6 else 1))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((41534 : ℚ) / 26973) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hBle1 : ∀ s ∈ ({7, 11, 13, 17, 77, 91, 119, 143, 187, 221} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 37 ({3} : Finset ℕ)) (w20Kappa s ({37} : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({37} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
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
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({37} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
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
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({37} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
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
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({37} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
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
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 77) (C := ({37} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 37 ≤ w20Kappa 77 ({37} : Finset ℕ) 37
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 37 ≤ D.factorization 37 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 37
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 77 ({37} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 91) (C := ({37} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 37 ≤ w20Kappa 91 ({37} : Finset ℕ) 37
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 37 ≤ D.factorization 37 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 37
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 91 ({37} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 119) (C := ({37} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 37 ≤ w20Kappa 119 ({37} : Finset ℕ) 37
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 37 ≤ D.factorization 37 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 37
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 119 ({37} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 143) (C := ({37} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 37 ≤ w20Kappa 143 ({37} : Finset ℕ) 37
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 37 ≤ D.factorization 37 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 37
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 143 ({37} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 187) (C := ({37} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 37 ≤ w20Kappa 187 ({37} : Finset ℕ) 37
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 37 ≤ D.factorization 37 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 37
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 187 ({37} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 221) (C := ({37} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 37 ≤ w20Kappa 221 ({37} : Finset ℕ) 37
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 37 ≤ D.factorization 37 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 37
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 221 ({37} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({7, 11, 13, 17, 77, 91, 119, 143, 187, 221} : Finset ℕ), (s : ℚ) * (((41534 : ℚ) / 26973) - w20Fprod (insert 37 ({3} : Finset ℕ)) (w20Kappa s ({37} : Finset ℕ)))) ≤
        ∑ s ∈ ({7, 11, 13, 17, 77, 91, 119, 143, 187, 221} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, htD]
    have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11, 13, 17, 77, 91, 119, 143, 187, 221} : Finset ℕ), (s : ℚ) * (((41534 : ℚ) / 26973) - w20Fprod (insert 37 ({3} : Finset ℕ)) (w20Kappa s ({37} : Finset ℕ)))) ≤ (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({7, 11, 13, 17, 77, 91, 119, 143, 187, 221} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((7 * 11 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfamQD]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((41534 : ℚ) / 26973) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Aqd_0001
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      linarith [hmul, hD1]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((41534 : ℝ) / 26973) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((41534 : ℚ) / 26973) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((41534 : ℝ) / 26973))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((41534 : ℝ) / 26973)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((41534 : ℝ) / 26973)) + 1 / 1000) ≤
        (Psi (M * 37) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((41534 : ℚ) / 26973) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hfL3 : 6 ≤ D'.factorization 3 := by
      have hle := hres 41 hq hdvdq
      rw [hcof_q, hprod'] at hle
      by_contra hc
      have hc1 : D'.factorization 3 ≤ 5 := by omega
      have h4 : 3 ^ D'.factorization 3 ≤ 3 ^ 5 := pow_le_pow_right₀ (by norm_num) hc1
      norm_num at hle h4
      omega
    have htD : (((15302 : ℚ) / 9963) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 41 then 1 else (if p = 3 then 6 else 1))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 41
          exact le_of_eq hbq.symm
        · show (6 : ℕ) ≤ D.factorization 3
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hfL3)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 41 ({3} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 41 then 1 else (if p = 3 then 6 else 1))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((15302 : ℚ) / 9963) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hBle1 : ∀ s ∈ ({7, 11, 13, 17, 77, 91, 119, 143, 187, 221} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 41 ({3} : Finset ℕ)) (w20Kappa s ({41} : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({41} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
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
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({41} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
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
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({41} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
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
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({41} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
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
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 77) (C := ({41} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 41 ≤ w20Kappa 77 ({41} : Finset ℕ) 41
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 41 ≤ D.factorization 41 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 41
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 77 ({41} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 91) (C := ({41} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 41 ≤ w20Kappa 91 ({41} : Finset ℕ) 41
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 41 ≤ D.factorization 41 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 41
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 91 ({41} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 119) (C := ({41} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 41 ≤ w20Kappa 119 ({41} : Finset ℕ) 41
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 41 ≤ D.factorization 41 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 41
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 119 ({41} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 143) (C := ({41} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 41 ≤ w20Kappa 143 ({41} : Finset ℕ) 41
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 41 ≤ D.factorization 41 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 41
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 143 ({41} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 187) (C := ({41} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 41 ≤ w20Kappa 187 ({41} : Finset ℕ) 41
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 41 ≤ D.factorization 41 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 41
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 187 ({41} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 221) (C := ({41} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 41 ≤ w20Kappa 221 ({41} : Finset ℕ) 41
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 41 ≤ D.factorization 41 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 41
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 221 ({41} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({7, 11, 13, 17, 77, 91, 119, 143, 187, 221} : Finset ℕ), (s : ℚ) * (((15302 : ℚ) / 9963) - w20Fprod (insert 41 ({3} : Finset ℕ)) (w20Kappa s ({41} : Finset ℕ)))) ≤
        ∑ s ∈ ({7, 11, 13, 17, 77, 91, 119, 143, 187, 221} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, htD]
    have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11, 13, 17, 77, 91, 119, 143, 187, 221} : Finset ℕ), (s : ℚ) * (((15302 : ℚ) / 9963) - w20Fprod (insert 41 ({3} : Finset ℕ)) (w20Kappa s ({41} : Finset ℕ)))) ≤ (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({7, 11, 13, 17, 77, 91, 119, 143, 187, 221} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((7 * 11 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfamQD]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((15302 : ℚ) / 9963) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Aqd_0002
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      linarith [hmul, hD1]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((15302 : ℝ) / 9963) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((15302 : ℚ) / 9963) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((15302 : ℝ) / 9963))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((15302 : ℝ) / 9963)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((15302 : ℝ) / 9963)) + 1 / 1000) ≤
        (Psi (M * 41) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((15302 : ℚ) / 9963) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hfL3 : 6 ≤ D'.factorization 3 := by
      have hle := hres 43 hq hdvdq
      rw [hcof_q, hprod'] at hle
      by_contra hc
      have hc1 : D'.factorization 3 ≤ 5 := by omega
      have h4 : 3 ^ D'.factorization 3 ≤ 3 ^ 5 := pow_le_pow_right₀ (by norm_num) hc1
      norm_num at hle h4
      omega
    have htD : (((48092 : ℚ) / 31347) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 43 then 1 else (if p = 3 then 6 else 1))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 43
          exact le_of_eq hbq.symm
        · show (6 : ℕ) ≤ D.factorization 3
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hfL3)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 43 ({3} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 43 then 1 else (if p = 3 then 6 else 1))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((48092 : ℚ) / 31347) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hBle1 : ∀ s ∈ ({7, 11, 13, 17, 77, 91, 119, 143, 187, 221} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 43 ({3} : Finset ℕ)) (w20Kappa s ({43} : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({43} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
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
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({43} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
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
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({43} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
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
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({43} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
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
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 77) (C := ({43} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 43 ≤ w20Kappa 77 ({43} : Finset ℕ) 43
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 43 ≤ D.factorization 43 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 43
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 77 ({43} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 91) (C := ({43} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 43 ≤ w20Kappa 91 ({43} : Finset ℕ) 43
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 43 ≤ D.factorization 43 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 43
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 91 ({43} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 119) (C := ({43} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 43 ≤ w20Kappa 119 ({43} : Finset ℕ) 43
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 43 ≤ D.factorization 43 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 43
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 119 ({43} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 143) (C := ({43} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 43 ≤ w20Kappa 143 ({43} : Finset ℕ) 43
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 43 ≤ D.factorization 43 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 43
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 143 ({43} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 187) (C := ({43} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 43 ≤ w20Kappa 187 ({43} : Finset ℕ) 43
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 43 ≤ D.factorization 43 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 43
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 187 ({43} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 221) (C := ({43} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 43 ≤ w20Kappa 221 ({43} : Finset ℕ) 43
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 43 ≤ D.factorization 43 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 43
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 221 ({43} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({7, 11, 13, 17, 77, 91, 119, 143, 187, 221} : Finset ℕ), (s : ℚ) * (((48092 : ℚ) / 31347) - w20Fprod (insert 43 ({3} : Finset ℕ)) (w20Kappa s ({43} : Finset ℕ)))) ≤
        ∑ s ∈ ({7, 11, 13, 17, 77, 91, 119, 143, 187, 221} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, htD]
    have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11, 13, 17, 77, 91, 119, 143, 187, 221} : Finset ℕ), (s : ℚ) * (((48092 : ℚ) / 31347) - w20Fprod (insert 43 ({3} : Finset ℕ)) (w20Kappa s ({43} : Finset ℕ)))) ≤ (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({7, 11, 13, 17, 77, 91, 119, 143, 187, 221} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((7 * 11 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfamQD]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((48092 : ℚ) / 31347) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Aqd_0003
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      linarith [hmul, hD1]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((48092 : ℝ) / 31347) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((48092 : ℚ) / 31347) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((48092 : ℝ) / 31347))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((48092 : ℝ) / 31347)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((48092 : ℝ) / 31347)) + 1 / 1000) ≤
        (Psi (M * 43) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((48092 : ℚ) / 31347) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hfL3 : 6 ≤ D'.factorization 3 := by
      have hle := hres 47 hq hdvdq
      rw [hcof_q, hprod'] at hle
      by_contra hc
      have hc1 : D'.factorization 3 ≤ 5 := by omega
      have h4 : 3 ^ D'.factorization 3 ≤ 3 ^ 5 := pow_le_pow_right₀ (by norm_num) hc1
      norm_num at hle h4
      omega
    have htD : (((17488 : ℚ) / 11421) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 47 then 1 else (if p = 3 then 6 else 1))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 47
          exact le_of_eq hbq.symm
        · show (6 : ℕ) ≤ D.factorization 3
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hfL3)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 47 ({3} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 47 then 1 else (if p = 3 then 6 else 1))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((17488 : ℚ) / 11421) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hBle1 : ∀ s ∈ ({7, 11, 13, 17, 77, 91, 119, 143, 187, 221} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 47 ({3} : Finset ℕ)) (w20Kappa s ({47} : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({47} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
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
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({47} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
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
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({47} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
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
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({47} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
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
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 77) (C := ({47} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 47 ≤ w20Kappa 77 ({47} : Finset ℕ) 47
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 47 ≤ D.factorization 47 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 47
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 77 ({47} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 91) (C := ({47} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 47 ≤ w20Kappa 91 ({47} : Finset ℕ) 47
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 47 ≤ D.factorization 47 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 47
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 91 ({47} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 119) (C := ({47} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 47 ≤ w20Kappa 119 ({47} : Finset ℕ) 47
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 47 ≤ D.factorization 47 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 47
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 119 ({47} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 143) (C := ({47} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 47 ≤ w20Kappa 143 ({47} : Finset ℕ) 47
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 47 ≤ D.factorization 47 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 47
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 143 ({47} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 187) (C := ({47} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 47 ≤ w20Kappa 187 ({47} : Finset ℕ) 47
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 47 ≤ D.factorization 47 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 47
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 187 ({47} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 221) (C := ({47} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 47 ≤ w20Kappa 221 ({47} : Finset ℕ) 47
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 47 ≤ D.factorization 47 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 47
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 221 ({47} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({7, 11, 13, 17, 77, 91, 119, 143, 187, 221} : Finset ℕ), (s : ℚ) * (((17488 : ℚ) / 11421) - w20Fprod (insert 47 ({3} : Finset ℕ)) (w20Kappa s ({47} : Finset ℕ)))) ≤
        ∑ s ∈ ({7, 11, 13, 17, 77, 91, 119, 143, 187, 221} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, htD]
    have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11, 13, 17, 77, 91, 119, 143, 187, 221} : Finset ℕ), (s : ℚ) * (((17488 : ℚ) / 11421) - w20Fprod (insert 47 ({3} : Finset ℕ)) (w20Kappa s ({47} : Finset ℕ)))) ≤ (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({7, 11, 13, 17, 77, 91, 119, 143, 187, 221} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((7 * 11 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfamQD]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((17488 : ℚ) / 11421) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Aqd_0004
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      linarith [hmul, hD1]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((17488 : ℝ) / 11421) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((17488 : ℚ) / 11421) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((17488 : ℝ) / 11421))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((17488 : ℝ) / 11421)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((17488 : ℝ) / 11421)) + 1 / 1000) ≤
        (Psi (M * 47) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((17488 : ℚ) / 11421) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hfL3 : 6 ≤ D'.factorization 3 := by
      have hle := hres 53 hq hdvdq
      rw [hcof_q, hprod'] at hle
      by_contra hc
      have hc1 : D'.factorization 3 ≤ 5 := by omega
      have h4 : 3 ^ D'.factorization 3 ≤ 3 ^ 5 := pow_le_pow_right₀ (by norm_num) hc1
      norm_num at hle h4
      omega
    have htD : (((2186 : ℚ) / 1431) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 53 then 1 else (if p = 3 then 6 else 1))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 53
          exact le_of_eq hbq.symm
        · show (6 : ℕ) ≤ D.factorization 3
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hfL3)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 53 ({3} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 53 then 1 else (if p = 3 then 6 else 1))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((2186 : ℚ) / 1431) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hBle1 : ∀ s ∈ ({7, 11, 13, 17, 77, 91, 119, 143, 187, 221} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 53 ({3} : Finset ℕ)) (w20Kappa s ({53} : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({53} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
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
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({53} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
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
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({53} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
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
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({53} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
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
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 77) (C := ({53} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 53 ≤ w20Kappa 77 ({53} : Finset ℕ) 53
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 53 ≤ D.factorization 53 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 53
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 77 ({53} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 91) (C := ({53} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 53 ≤ w20Kappa 91 ({53} : Finset ℕ) 53
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 53 ≤ D.factorization 53 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 53
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 91 ({53} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 119) (C := ({53} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 53 ≤ w20Kappa 119 ({53} : Finset ℕ) 53
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 53 ≤ D.factorization 53 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 53
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 119 ({53} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 143) (C := ({53} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 53 ≤ w20Kappa 143 ({53} : Finset ℕ) 53
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 53 ≤ D.factorization 53 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 53
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 143 ({53} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 187) (C := ({53} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 53 ≤ w20Kappa 187 ({53} : Finset ℕ) 53
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 53 ≤ D.factorization 53 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 53
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 187 ({53} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 221) (C := ({53} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 53 ≤ w20Kappa 221 ({53} : Finset ℕ) 53
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 53 ≤ D.factorization 53 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 53
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 221 ({53} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({7, 11, 13, 17, 77, 91, 119, 143, 187, 221} : Finset ℕ), (s : ℚ) * (((2186 : ℚ) / 1431) - w20Fprod (insert 53 ({3} : Finset ℕ)) (w20Kappa s ({53} : Finset ℕ)))) ≤
        ∑ s ∈ ({7, 11, 13, 17, 77, 91, 119, 143, 187, 221} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, htD]
    have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11, 13, 17, 77, 91, 119, 143, 187, 221} : Finset ℕ), (s : ℚ) * (((2186 : ℚ) / 1431) - w20Fprod (insert 53 ({3} : Finset ℕ)) (w20Kappa s ({53} : Finset ℕ)))) ≤ (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({7, 11, 13, 17, 77, 91, 119, 143, 187, 221} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((7 * 11 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfamQD]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((2186 : ℚ) / 1431) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Aqd_0005
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      linarith [hmul, hD1]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((2186 : ℝ) / 1431) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((2186 : ℚ) / 1431) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((2186 : ℝ) / 1431))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((2186 : ℝ) / 1431)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((2186 : ℝ) / 1431)) + 1 / 1000) ≤
        (Psi (M * 53) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((2186 : ℚ) / 1431) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hfL3 : 6 ≤ D'.factorization 3 := by
      have hle := hres 59 hq hdvdq
      rw [hcof_q, hprod'] at hle
      by_contra hc
      have hc1 : D'.factorization 3 ≤ 5 := by omega
      have h4 : 3 ^ D'.factorization 3 ≤ 3 ^ 5 := pow_le_pow_right₀ (by norm_num) hc1
      norm_num at hle h4
      omega
    have htD : (((21860 : ℚ) / 14337) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 59 then 1 else (if p = 3 then 6 else 1))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 59
          exact le_of_eq hbq.symm
        · show (6 : ℕ) ≤ D.factorization 3
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hfL3)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 59 ({3} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 59 then 1 else (if p = 3 then 6 else 1))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((21860 : ℚ) / 14337) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hBle1 : ∀ s ∈ ({7, 11, 13, 17, 77, 91, 119, 143, 187, 221} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 59 ({3} : Finset ℕ)) (w20Kappa s ({59} : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({59} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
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
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({59} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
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
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({59} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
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
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({59} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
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
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 77) (C := ({59} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 59 ≤ w20Kappa 77 ({59} : Finset ℕ) 59
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 59 ≤ D.factorization 59 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 59
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 77 ({59} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 91) (C := ({59} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 59 ≤ w20Kappa 91 ({59} : Finset ℕ) 59
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 59 ≤ D.factorization 59 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 59
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 91 ({59} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 119) (C := ({59} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 59 ≤ w20Kappa 119 ({59} : Finset ℕ) 59
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 59 ≤ D.factorization 59 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 59
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 119 ({59} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 143) (C := ({59} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 59 ≤ w20Kappa 143 ({59} : Finset ℕ) 59
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 59 ≤ D.factorization 59 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 59
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 143 ({59} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 187) (C := ({59} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 59 ≤ w20Kappa 187 ({59} : Finset ℕ) 59
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 59 ≤ D.factorization 59 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 59
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 187 ({59} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 221) (C := ({59} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 59 ≤ w20Kappa 221 ({59} : Finset ℕ) 59
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 59 ≤ D.factorization 59 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 59
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 221 ({59} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({7, 11, 13, 17, 77, 91, 119, 143, 187, 221} : Finset ℕ), (s : ℚ) * (((21860 : ℚ) / 14337) - w20Fprod (insert 59 ({3} : Finset ℕ)) (w20Kappa s ({59} : Finset ℕ)))) ≤
        ∑ s ∈ ({7, 11, 13, 17, 77, 91, 119, 143, 187, 221} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, htD]
    have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11, 13, 17, 77, 91, 119, 143, 187, 221} : Finset ℕ), (s : ℚ) * (((21860 : ℚ) / 14337) - w20Fprod (insert 59 ({3} : Finset ℕ)) (w20Kappa s ({59} : Finset ℕ)))) ≤ (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({7, 11, 13, 17, 77, 91, 119, 143, 187, 221} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((7 * 11 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfamQD]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((21860 : ℚ) / 14337) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Aqd_0006
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      linarith [hmul, hD1]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((21860 : ℝ) / 14337) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((21860 : ℚ) / 14337) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((21860 : ℝ) / 14337))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((21860 : ℝ) / 14337)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((21860 : ℝ) / 14337)) + 1 / 1000) ≤
        (Psi (M * 59) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((21860 : ℚ) / 14337) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hfL3 : 7 ≤ D'.factorization 3 := by
      have hle := hres 61 hq hdvdq
      rw [hcof_q, hprod'] at hle
      by_contra hc
      have hc1 : D'.factorization 3 ≤ 6 := by omega
      have h4 : 3 ^ D'.factorization 3 ≤ 3 ^ 6 := pow_le_pow_right₀ (by norm_num) hc1
      norm_num at hle h4
      omega
    have htD : (((203360 : ℚ) / 133407) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 61 then 1 else (if p = 3 then 7 else 1))) (by
        intro p hp
        rw [hsuppD] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 61
          exact le_of_eq hbq.symm
        · show (7 : ℕ) ≤ D.factorization 3
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hfL3)
      rw [hsuppD] at hprod
      have heval : (∏ p ∈ insert 61 ({3} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 61 then 1 else (if p = 3 then 7 else 1))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((203360 : ℚ) / 133407) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hBle1 : ∀ s ∈ ({7, 11, 13, 17, 77, 91, 119, 143, 187, 221, 1001, 1309, 1547} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 61 ({3} : Finset ℕ)) (w20Kappa s ({61} : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({61} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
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
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({61} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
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
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({61} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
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
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({61} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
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
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 77) (C := ({61} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 61 ≤ w20Kappa 77 ({61} : Finset ℕ) 61
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 61 ≤ D.factorization 61 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 61
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 77 ({61} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 91) (C := ({61} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 61 ≤ w20Kappa 91 ({61} : Finset ℕ) 61
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 61 ≤ D.factorization 61 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 61
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 91 ({61} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 119) (C := ({61} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 61 ≤ w20Kappa 119 ({61} : Finset ℕ) 61
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 61 ≤ D.factorization 61 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 61
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 119 ({61} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 143) (C := ({61} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 61 ≤ w20Kappa 143 ({61} : Finset ℕ) 61
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 61 ≤ D.factorization 61 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 61
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 143 ({61} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 187) (C := ({61} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 61 ≤ w20Kappa 187 ({61} : Finset ℕ) 61
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 61 ≤ D.factorization 61 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 61
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 187 ({61} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 221) (C := ({61} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 61 ≤ w20Kappa 221 ({61} : Finset ℕ) 61
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 61 ≤ D.factorization 61 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 61
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 221 ({61} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 1001) (C := ({61} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 61 ≤ w20Kappa 1001 ({61} : Finset ℕ) 61
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 61 ≤ D.factorization 61 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 61
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 1001 ({61} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 1309) (C := ({61} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 61 ≤ w20Kappa 1309 ({61} : Finset ℕ) 61
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 61 ≤ D.factorization 61 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 61
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 1309 ({61} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 1547) (C := ({61} : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hsuppD] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 61 ≤ w20Kappa 1547 ({61} : Finset ℕ) 61
          unfold w20Kappa
          rw [if_pos (by decide)]
          apply le_min
          · have hle3 : e.factorization 61 ≤ D.factorization 61 :=
              (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 61
            rw [hbq] at hle3
            exact hle3
          · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 3 ≤ w20Kappa 1547 ({61} : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hsuppD] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({7, 11, 13, 17, 77, 91, 119, 143, 187, 221, 1001, 1309, 1547} : Finset ℕ), (s : ℚ) * (((203360 : ℚ) / 133407) - w20Fprod (insert 61 ({3} : Finset ℕ)) (w20Kappa s ({61} : Finset ℕ)))) ≤
        ∑ s ∈ ({7, 11, 13, 17, 77, 91, 119, 143, 187, 221, 1001, 1309, 1547} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, htD]
    have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11, 13, 17, 77, 91, 119, 143, 187, 221, 1001, 1309, 1547} : Finset ℕ), (s : ℚ) * (((203360 : ℚ) / 133407) - w20Fprod (insert 61 ({3} : Finset ℕ)) (w20Kappa s ({61} : Finset ℕ)))) ≤ (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({7, 11, 13, 17, 77, 91, 119, 143, 187, 221, 1001, 1309, 1547} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((7 * 11 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfamQD]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((203360 : ℚ) / 133407) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Aqd_0007
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      linarith [hmul, hD1]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((203360 : ℝ) / 133407) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((203360 : ℚ) / 133407) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((203360 : ℝ) / 133407))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((203360 : ℝ) / 133407)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((203360 : ℝ) / 133407)) + 1 / 1000) ≤
        (Psi (M * 61) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((203360 : ℚ) / 133407) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]

set_option maxHeartbeats 6400000 in
theorem w19gapA_qd_1 {M q D D' : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({7} : Finset ℕ)) (hqmem : q ∈ w12QsA) :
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
  have hsuppD : D.primeFactors = insert q ({7} : Finset ℕ) := by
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
  have hR0val : (3 * 11 * 13 * 17 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((3 * 11 * 13 * 17 : ℕ)).primeFactors = ({3, 11, 13, 17} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 3 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 11 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 13 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 17 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 3, 11, 13, 17, 33, 39, 51, 143, 187, 221, 429, 561, 663, 2431, 7293} ⊆ ((3 * 11 * 13 * 17 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (3 * 11 * 13 * 17 : ℕ) ∣ M / D' := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hD'dvdM) (Nat.pos_of_ne_zero hD'0)).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hD'dvdM]
    show ((3 * 11 * 13 * 17 : ℕ)).factorization p ≤ M.factorization p - D'.factorization p
    by_cases hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((3 * 11 * 13 * 17 : ℕ)).factorization 3 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 3 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
        have h3 : 1 ≤ M.factorization 3 := (w20_betaA_min3 hβ)
        omega
      · have h1 : ((3 * 11 * 13 * 17 : ℕ)).factorization 7 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((3 * 11 * 13 * 17 : ℕ)).factorization 11 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 11 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
        have h3 : 1 ≤ M.factorization 11 := (w20_betaA_min11 hβ)
        omega
      · have h1 : ((3 * 11 * 13 * 17 : ℕ)).factorization 13 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 13 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
        have h3 : 1 ≤ M.factorization 13 := (w20_betaA_min13 hβ)
        omega
      · have h1 : ((3 * 11 * 13 * 17 : ℕ)).factorization 17 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 17 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
        have h3 : 1 ≤ M.factorization 17 := (w20_betaA_min17 hβ)
        omega
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp7 : p ≠ 7 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp13 : p ≠ 13 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((3 * 11 * 13 * 17 : ℕ)).factorization p = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp7, hp11, hp13, hp17]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (3 * 11 * 13 * 17 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((3 * 11 * 13 * 17 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
    rw [hR0pf] at h1
    have h2 : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpD, hDne⟩
    rw [hsuppD] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with h | h <;> first | (subst h; simp at hqPV) | norm_num at h
  have hR0dvdMq : (3 * 11 * 13 * 17 : ℕ) ∣ (M * q) / D := by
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
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  have hpart : ∀ c : ℕ, (∑ e ∈ D.divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
      (∑ e ∈ D.divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) = I D :=
    fun c => w20_sum_inv_split hD0 c
  have hfamQD : (D : ℚ) * (∑ s ∈ ((3 * 11 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi (M * q) (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := (M * q)) (D := D) (R0 := (3 * 11 * 13 * 17 : ℕ)) (X := D) (mul_ne_zero hMne hq.ne_zero) hDne hDdvdMq hR0dvdMq (by norm_num) hdisj
    have h2 : (∑ s ∈ ((3 * 11 * 13 * 17 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((3 * 11 * 13 * 17 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((3 * 11 * 13 * 17 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((3 * 11 * 13 * 17 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((3 * 11 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((3 * 11 * 13 * 17 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) - (D : ℚ) * I D := by
      rw [← hsplit]
      ring
    linarith [h, h4, hσ]
  have hprod' : D' = 7 ^ D'.factorization 7 := by
    have h := Nat.prod_primeFactors_pow_factorization hD'0
    rw [hS', Finset.prod_singleton] at h
    exact h
  have hcof_p : w8Cofactor D 7 = q := by
    unfold w8Cofactor
    nth_rewrite 1 [hDeq]
    rw [hexpD 7 (haqD 7 (by decide))]
    nth_rewrite 1 [hprod']
    rw [mul_comm q _]
    exact Nat.mul_div_cancel_left q (pow_pos (by norm_num) _)
  have hcof_q : w8Cofactor D q = D' := by
    unfold w8Cofactor
    rw [hbq, hDeq]
    simp only [pow_one]
    exact Nat.mul_div_cancel_left D' hq.pos
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso
    have hle := hres 7 (by norm_num) hdvdD7
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 7 (by norm_num) hdvdD7
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 7 (by norm_num) hdvdD7
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 7 (by norm_num) hdvdD7
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 7 (by norm_num) hdvdD7
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 7 (by norm_num) hdvdD7
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 7 (by norm_num) hdvdD7
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 7 (by norm_num) hdvdD7
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 7 (by norm_num) hdvdD7
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 7 (by norm_num) hdvdD7
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 7 (by norm_num) hdvdD7
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 7 (by norm_num) hdvdD7
    rw [hcof_p] at hle
    norm_num at hle

set_option maxHeartbeats 6400000 in
theorem w19gapA_qd_2 {M q D D' : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({11} : Finset ℕ)) (hqmem : q ∈ w12QsA) :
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
  have hsuppD : D.primeFactors = insert q ({11} : Finset ℕ) := by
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
  have hR0val : (3 * 7 * 13 * 17 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((3 * 7 * 13 * 17 : ℕ)).primeFactors = ({3, 7, 13, 17} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 3 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 7 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 13 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 17 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 3, 7, 13, 17, 21, 39, 51, 91, 119, 221, 273, 357, 663, 1547, 4641} ⊆ ((3 * 7 * 13 * 17 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (3 * 7 * 13 * 17 : ℕ) ∣ M / D' := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hD'dvdM) (Nat.pos_of_ne_zero hD'0)).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hD'dvdM]
    show ((3 * 7 * 13 * 17 : ℕ)).factorization p ≤ M.factorization p - D'.factorization p
    by_cases hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((3 * 7 * 13 * 17 : ℕ)).factorization 3 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 3 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
        have h3 : 1 ≤ M.factorization 3 := (w20_betaA_min3 hβ)
        omega
      · have h1 : ((3 * 7 * 13 * 17 : ℕ)).factorization 7 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 7 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
        have h3 : 1 ≤ M.factorization 7 := (w20_betaA_min7 hβ)
        omega
      · have h1 : ((3 * 7 * 13 * 17 : ℕ)).factorization 11 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((3 * 7 * 13 * 17 : ℕ)).factorization 13 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 13 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
        have h3 : 1 ≤ M.factorization 13 := (w20_betaA_min13 hβ)
        omega
      · have h1 : ((3 * 7 * 13 * 17 : ℕ)).factorization 17 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 17 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
        have h3 : 1 ≤ M.factorization 17 := (w20_betaA_min17 hβ)
        omega
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp7 : p ≠ 7 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp13 : p ≠ 13 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((3 * 7 * 13 * 17 : ℕ)).factorization p = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp7, hp11, hp13, hp17]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (3 * 7 * 13 * 17 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((3 * 7 * 13 * 17 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
    rw [hR0pf] at h1
    have h2 : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpD, hDne⟩
    rw [hsuppD] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with h | h <;> first | (subst h; simp at hqPV) | norm_num at h
  have hR0dvdMq : (3 * 7 * 13 * 17 : ℕ) ∣ (M * q) / D := by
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
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  have hpart : ∀ c : ℕ, (∑ e ∈ D.divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
      (∑ e ∈ D.divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) = I D :=
    fun c => w20_sum_inv_split hD0 c
  have hfamQD : (D : ℚ) * (∑ s ∈ ((3 * 7 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi (M * q) (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := (M * q)) (D := D) (R0 := (3 * 7 * 13 * 17 : ℕ)) (X := D) (mul_ne_zero hMne hq.ne_zero) hDne hDdvdMq hR0dvdMq (by norm_num) hdisj
    have h2 : (∑ s ∈ ((3 * 7 * 13 * 17 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((3 * 7 * 13 * 17 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((3 * 7 * 13 * 17 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((3 * 7 * 13 * 17 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((3 * 7 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((3 * 7 * 13 * 17 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) - (D : ℚ) * I D := by
      rw [← hsplit]
      ring
    linarith [h, h4, hσ]
  have hprod' : D' = 11 ^ D'.factorization 11 := by
    have h := Nat.prod_primeFactors_pow_factorization hD'0
    rw [hS', Finset.prod_singleton] at h
    exact h
  have hcof_p : w8Cofactor D 11 = q := by
    unfold w8Cofactor
    nth_rewrite 1 [hDeq]
    rw [hexpD 11 (haqD 11 (by decide))]
    nth_rewrite 1 [hprod']
    rw [mul_comm q _]
    exact Nat.mul_div_cancel_left q (pow_pos (by norm_num) _)
  have hcof_q : w8Cofactor D q = D' := by
    unfold w8Cofactor
    rw [hbq, hDeq]
    simp only [pow_one]
    exact Nat.mul_div_cancel_left D' hq.pos
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso
    have hle := hres 11 (by norm_num) hdvdD11
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 11 (by norm_num) hdvdD11
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 11 (by norm_num) hdvdD11
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 11 (by norm_num) hdvdD11
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 11 (by norm_num) hdvdD11
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 11 (by norm_num) hdvdD11
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 11 (by norm_num) hdvdD11
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 11 (by norm_num) hdvdD11
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 11 (by norm_num) hdvdD11
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 11 (by norm_num) hdvdD11
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 11 (by norm_num) hdvdD11
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 11 (by norm_num) hdvdD11
    rw [hcof_p] at hle
    norm_num at hle

set_option maxHeartbeats 6400000 in
theorem w19gapA_qd_3 {M q D D' : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({13} : Finset ℕ)) (hqmem : q ∈ w12QsA) :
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
  have hsuppD : D.primeFactors = insert q ({13} : Finset ℕ) := by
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
  have hR0val : (3 * 7 * 11 * 17 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((3 * 7 * 11 * 17 : ℕ)).primeFactors = ({3, 7, 11, 17} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 3 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 7 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 11 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 17 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 3, 7, 11, 17, 21, 33, 51, 77, 119, 187, 231, 357, 561, 1309, 3927} ⊆ ((3 * 7 * 11 * 17 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (3 * 7 * 11 * 17 : ℕ) ∣ M / D' := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hD'dvdM) (Nat.pos_of_ne_zero hD'0)).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hD'dvdM]
    show ((3 * 7 * 11 * 17 : ℕ)).factorization p ≤ M.factorization p - D'.factorization p
    by_cases hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((3 * 7 * 11 * 17 : ℕ)).factorization 3 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 3 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
        have h3 : 1 ≤ M.factorization 3 := (w20_betaA_min3 hβ)
        omega
      · have h1 : ((3 * 7 * 11 * 17 : ℕ)).factorization 7 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 7 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
        have h3 : 1 ≤ M.factorization 7 := (w20_betaA_min7 hβ)
        omega
      · have h1 : ((3 * 7 * 11 * 17 : ℕ)).factorization 11 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 11 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
        have h3 : 1 ≤ M.factorization 11 := (w20_betaA_min11 hβ)
        omega
      · have h1 : ((3 * 7 * 11 * 17 : ℕ)).factorization 13 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((3 * 7 * 11 * 17 : ℕ)).factorization 17 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 17 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
        have h3 : 1 ≤ M.factorization 17 := (w20_betaA_min17 hβ)
        omega
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp7 : p ≠ 7 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp13 : p ≠ 13 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((3 * 7 * 11 * 17 : ℕ)).factorization p = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp7, hp11, hp13, hp17]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (3 * 7 * 11 * 17 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((3 * 7 * 11 * 17 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
    rw [hR0pf] at h1
    have h2 : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpD, hDne⟩
    rw [hsuppD] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with h | h <;> first | (subst h; simp at hqPV) | norm_num at h
  have hR0dvdMq : (3 * 7 * 11 * 17 : ℕ) ∣ (M * q) / D := by
    have hdiv : (M * q) / D = M / D' := by
      rw [hDeq, mul_comm M q, Nat.mul_div_mul_left _ _ hq.pos]
    rw [hdiv]
    exact hR0dvd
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
  have hfamQD : (D : ℚ) * (∑ s ∈ ((3 * 7 * 11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi (M * q) (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := (M * q)) (D := D) (R0 := (3 * 7 * 11 * 17 : ℕ)) (X := D) (mul_ne_zero hMne hq.ne_zero) hDne hDdvdMq hR0dvdMq (by norm_num) hdisj
    have h2 : (∑ s ∈ ((3 * 7 * 11 * 17 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((3 * 7 * 11 * 17 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((3 * 7 * 11 * 17 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((3 * 7 * 11 * 17 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((3 * 7 * 11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((3 * 7 * 11 * 17 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) - (D : ℚ) * I D := by
      rw [← hsplit]
      ring
    linarith [h, h4, hσ]
  have hprod' : D' = 13 ^ D'.factorization 13 := by
    have h := Nat.prod_primeFactors_pow_factorization hD'0
    rw [hS', Finset.prod_singleton] at h
    exact h
  have hcof_p : w8Cofactor D 13 = q := by
    unfold w8Cofactor
    nth_rewrite 1 [hDeq]
    rw [hexpD 13 (haqD 13 (by decide))]
    nth_rewrite 1 [hprod']
    rw [mul_comm q _]
    exact Nat.mul_div_cancel_left q (pow_pos (by norm_num) _)
  have hcof_q : w8Cofactor D q = D' := by
    unfold w8Cofactor
    rw [hbq, hDeq]
    simp only [pow_one]
    exact Nat.mul_div_cancel_left D' hq.pos
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso
    have hle := hres 13 (by norm_num) hdvdD13
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 13 (by norm_num) hdvdD13
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 13 (by norm_num) hdvdD13
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 13 (by norm_num) hdvdD13
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 13 (by norm_num) hdvdD13
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 13 (by norm_num) hdvdD13
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 13 (by norm_num) hdvdD13
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 13 (by norm_num) hdvdD13
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 13 (by norm_num) hdvdD13
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 13 (by norm_num) hdvdD13
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 13 (by norm_num) hdvdD13
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 13 (by norm_num) hdvdD13
    rw [hcof_p] at hle
    norm_num at hle




open Finset

set_option maxHeartbeats 6400000 in
theorem w19gapA_qd_4 {M q D D' : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({17} : Finset ℕ)) (hqmem : q ∈ w12QsA) :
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
  have hsuppD : D.primeFactors = insert q ({17} : Finset ℕ) := by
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
  have hR0val : (3 * 7 * 11 * 13 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((3 * 7 * 11 * 13 : ℕ)).primeFactors = ({3, 7, 11, 13} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 3 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 7 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 11 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 13 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 3, 7, 11, 13, 21, 33, 39, 77, 91, 143, 231, 273, 429, 1001, 3003} ⊆ ((3 * 7 * 11 * 13 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (3 * 7 * 11 * 13 : ℕ) ∣ M / D' := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hD'dvdM) (Nat.pos_of_ne_zero hD'0)).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hD'dvdM]
    show ((3 * 7 * 11 * 13 : ℕ)).factorization p ≤ M.factorization p - D'.factorization p
    by_cases hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((3 * 7 * 11 * 13 : ℕ)).factorization 3 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 3 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
        have h3 : 1 ≤ M.factorization 3 := (w20_betaA_min3 hβ)
        omega
      · have h1 : ((3 * 7 * 11 * 13 : ℕ)).factorization 7 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 7 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
        have h3 : 1 ≤ M.factorization 7 := (w20_betaA_min7 hβ)
        omega
      · have h1 : ((3 * 7 * 11 * 13 : ℕ)).factorization 11 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 11 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
        have h3 : 1 ≤ M.factorization 11 := (w20_betaA_min11 hβ)
        omega
      · have h1 : ((3 * 7 * 11 * 13 : ℕ)).factorization 13 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 13 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
        have h3 : 1 ≤ M.factorization 13 := (w20_betaA_min13 hβ)
        omega
      · have h1 : ((3 * 7 * 11 * 13 : ℕ)).factorization 17 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp7 : p ≠ 7 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp13 : p ≠ 13 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((3 * 7 * 11 * 13 : ℕ)).factorization p = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp7, hp11, hp13, hp17]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (3 * 7 * 11 * 13 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((3 * 7 * 11 * 13 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
    rw [hR0pf] at h1
    have h2 : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpD, hDne⟩
    rw [hsuppD] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with h | h <;> first | (subst h; simp at hqPV) | norm_num at h
  have hR0dvdMq : (3 * 7 * 11 * 13 : ℕ) ∣ (M * q) / D := by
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
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  have hpart : ∀ c : ℕ, (∑ e ∈ D.divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
      (∑ e ∈ D.divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) = I D :=
    fun c => w20_sum_inv_split hD0 c
  have hfamQD : (D : ℚ) * (∑ s ∈ ((3 * 7 * 11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi (M * q) (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := (M * q)) (D := D) (R0 := (3 * 7 * 11 * 13 : ℕ)) (X := D) (mul_ne_zero hMne hq.ne_zero) hDne hDdvdMq hR0dvdMq (by norm_num) hdisj
    have h2 : (∑ s ∈ ((3 * 7 * 11 * 13 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((3 * 7 * 11 * 13 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((3 * 7 * 11 * 13 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((3 * 7 * 11 * 13 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((3 * 7 * 11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((3 * 7 * 11 * 13 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) - (D : ℚ) * I D := by
      rw [← hsplit]
      ring
    linarith [h, h4, hσ]
  have hprod' : D' = 17 ^ D'.factorization 17 := by
    have h := Nat.prod_primeFactors_pow_factorization hD'0
    rw [hS', Finset.prod_singleton] at h
    exact h
  have hcof_p : w8Cofactor D 17 = q := by
    unfold w8Cofactor
    nth_rewrite 1 [hDeq]
    rw [hexpD 17 (haqD 17 (by decide))]
    nth_rewrite 1 [hprod']
    rw [mul_comm q _]
    exact Nat.mul_div_cancel_left q (pow_pos (by norm_num) _)
  have hcof_q : w8Cofactor D q = D' := by
    unfold w8Cofactor
    rw [hbq, hDeq]
    simp only [pow_one]
    exact Nat.mul_div_cancel_left D' hq.pos
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso
    have hle := hres 17 (by norm_num) hdvdD17
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 17 (by norm_num) hdvdD17
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 17 (by norm_num) hdvdD17
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 17 (by norm_num) hdvdD17
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 17 (by norm_num) hdvdD17
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 17 (by norm_num) hdvdD17
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 17 (by norm_num) hdvdD17
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 17 (by norm_num) hdvdD17
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 17 (by norm_num) hdvdD17
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 17 (by norm_num) hdvdD17
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 17 (by norm_num) hdvdD17
    rw [hcof_p] at hle
    norm_num at hle
  · exfalso
    have hle := hres 17 (by norm_num) hdvdD17
    rw [hcof_p] at hle
    norm_num at hle

set_option maxHeartbeats 6400000 in
theorem w19gapA_qd_5 {M q D D' : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({3, 7} : Finset ℕ)) (hqmem : q ∈ w12QsA) :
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
  have hsuppD : D.primeFactors = insert q ({3, 7} : Finset ℕ) := by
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
  have hR0val : (11 * 13 * 17 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((11 * 13 * 17 : ℕ)).primeFactors = ({11, 13, 17} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 11 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 13 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 17 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 11, 13, 17, 143, 187, 221, 2431} ⊆ ((11 * 13 * 17 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (11 * 13 * 17 : ℕ) ∣ M / D' := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hD'dvdM) (Nat.pos_of_ne_zero hD'0)).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hD'dvdM]
    show ((11 * 13 * 17 : ℕ)).factorization p ≤ M.factorization p - D'.factorization p
    by_cases hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((11 * 13 * 17 : ℕ)).factorization 3 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((11 * 13 * 17 : ℕ)).factorization 7 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((11 * 13 * 17 : ℕ)).factorization 11 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 11 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
        have h3 : 1 ≤ M.factorization 11 := (w20_betaA_min11 hβ)
        omega
      · have h1 : ((11 * 13 * 17 : ℕ)).factorization 13 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 13 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
        have h3 : 1 ≤ M.factorization 13 := (w20_betaA_min13 hβ)
        omega
      · have h1 : ((11 * 13 * 17 : ℕ)).factorization 17 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 17 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
        have h3 : 1 ≤ M.factorization 17 := (w20_betaA_min17 hβ)
        omega
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp7 : p ≠ 7 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp13 : p ≠ 13 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((11 * 13 * 17 : ℕ)).factorization p = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp7, hp11, hp13, hp17]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (11 * 13 * 17 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((11 * 13 * 17 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
    rw [hR0pf] at h1
    have h2 : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpD, hDne⟩
    rw [hsuppD] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h <;> first | (subst h; simp at hqPV) | norm_num at h
  have hR0dvdMq : (11 * 13 * 17 : ℕ) ∣ (M * q) / D := by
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
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  have hpart : ∀ c : ℕ, (∑ e ∈ D.divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
      (∑ e ∈ D.divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) = I D :=
    fun c => w20_sum_inv_split hD0 c
  have hfamQD : (D : ℚ) * (∑ s ∈ ((11 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi (M * q) (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := (M * q)) (D := D) (R0 := (11 * 13 * 17 : ℕ)) (X := D) (mul_ne_zero hMne hq.ne_zero) hDne hDdvdMq hR0dvdMq (by norm_num) hdisj
    have h2 : (∑ s ∈ ((11 * 13 * 17 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((11 * 13 * 17 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((11 * 13 * 17 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((11 * 13 * 17 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((11 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((11 * 13 * 17 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) - (D : ℚ) * I D := by
      rw [← hsplit]
      ring
    linarith [h, h4, hσ]
  have hprod' : D' = 3 ^ D'.factorization 3 * 7 ^ D'.factorization 7 := by
    have h := Nat.prod_primeFactors_pow_factorization hD'0
    rw [hS', Finset.prod_pair (by norm_num)] at h
    exact h
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · by_cases hb3 : D.factorization 3 ≤ 1
    · exfalso
      have hcof73 : w8Cofactor D 7 = 5 * 3 ^ D.factorization 3 := by
          have h1 : w8Cofactor D 7 * 7 ^ D.factorization 7 = D :=
            Nat.div_mul_cancel (Nat.ordProj_dvd D 7)
          have h2 : (5 * 3 ^ D.factorization 3) * 7 ^ D.factorization 7 = D := by
            rw [hexpD 7 (haqD 7 (by decide)), hexpD 3 (haqD 3 (by decide)), hDeq]
            nth_rewrite 3 [hprod']
            ring
          exact Nat.mul_right_cancel (m := 7 ^ D.factorization 7) (pow_pos (by norm_num) _) (by rw [h1, h2])
      have hb3eqD : D.factorization 3 = 1 := by
        have hfD3 : 1 ≤ D.factorization 3 := by
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hf3
        omega
      have hle := hres 7 (by norm_num) hdvdD7
      rw [hcof73, hb3eqD] at hle
      norm_num at hle
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have hcof73 : w8Cofactor D 7 = 5 * 3 ^ D.factorization 3 := by
        have h1 : w8Cofactor D 7 * 7 ^ D.factorization 7 = D :=
          Nat.div_mul_cancel (Nat.ordProj_dvd D 7)
        have h2 : (5 * 3 ^ D.factorization 3) * 7 ^ D.factorization 7 = D := by
          rw [hexpD 7 (haqD 7 (by decide)), hexpD 3 (haqD 3 (by decide)), hDeq]
          nth_rewrite 3 [hprod']
          ring
        exact Nat.mul_right_cancel (m := 7 ^ D.factorization 7) (pow_pos (by norm_num) _) (by rw [h1, h2])
      have hfL3 : 3 ≤ D'.factorization 3 := by
        have hle := hres 7 (by norm_num) hdvdD7
        rw [hcof73, hexpD 3 (haqD 3 (by decide))] at hle
        by_contra hc
        have hc1 : D'.factorization 3 ≤ 2 := by omega
        have h4 : 3 ^ D'.factorization 3 ≤ 3 ^ 2 := pow_le_pow_right₀ (by norm_num) hc1
        have hlt : 5 * 3 ^ 2 < 12 * 7 := by norm_num
        have hle2 : 5 * 3 ^ D'.factorization 3 ≤ 5 * 3 ^ 2 := Nat.mul_le_mul_left _ h4
        omega
      have hcof37 : w8Cofactor D 3 = 5 * 7 ^ D.factorization 7 := by
        have h1 : w8Cofactor D 3 * 3 ^ D.factorization 3 = D :=
          Nat.div_mul_cancel (Nat.ordProj_dvd D 3)
        have h2 : (5 * 7 ^ D.factorization 7) * 3 ^ D.factorization 3 = D := by
          rw [hexpD 3 (haqD 3 (by decide)), hexpD 7 (haqD 7 (by decide)), hDeq]
          nth_rewrite 3 [hprod']
          ring
        exact Nat.mul_right_cancel (m := 3 ^ D.factorization 3) (pow_pos (by norm_num) _) (by rw [h1, h2])
      have hfL7 : 2 ≤ D'.factorization 7 := by
        have hle := hres 3 (by norm_num) hdvdD3
        rw [hcof37, hexpD 7 (haqD 7 (by decide))] at hle
        by_contra hc
        have hc1 : D'.factorization 7 ≤ 1 := by omega
        have h4 : 7 ^ D'.factorization 7 ≤ 7 ^ 1 := pow_le_pow_right₀ (by norm_num) hc1
        have hlt : 5 * 7 ^ 1 < 12 * 3 := by norm_num
        have hle2 : 5 * 7 ^ D'.factorization 7 ≤ 5 * 7 ^ 1 := Nat.mul_le_mul_left _ h4
        omega
      have htD : (((304 : ℚ) / 147) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 5 then 1 else (if p = 3 then 3 else (if p = 7 then 2 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 5
            exact le_of_eq hbq.symm
          · show (3 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (2 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hfL7)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 5 ({3, 7} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 5 then 1 else (if p = 3 then 3 else (if p = 7 then 2 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((304 : ℚ) / 147) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      exfalso
      have h2 : (2 : ℚ) ≤ (((304 : ℚ) / 147) : ℚ) := by norm_num
      linarith [htD, hIlt2, h2]
  · by_cases hb3 : D.factorization 3 ≤ 1
    · exfalso
      have hcof73 : w8Cofactor D 7 = 19 * 3 ^ D.factorization 3 := by
          have h1 : w8Cofactor D 7 * 7 ^ D.factorization 7 = D :=
            Nat.div_mul_cancel (Nat.ordProj_dvd D 7)
          have h2 : (19 * 3 ^ D.factorization 3) * 7 ^ D.factorization 7 = D := by
            rw [hexpD 7 (haqD 7 (by decide)), hexpD 3 (haqD 3 (by decide)), hDeq]
            nth_rewrite 3 [hprod']
            ring
          exact Nat.mul_right_cancel (m := 7 ^ D.factorization 7) (pow_pos (by norm_num) _) (by rw [h1, h2])
      have hb3eqD : D.factorization 3 = 1 := by
        have hfD3 : 1 ≤ D.factorization 3 := by
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hf3
        omega
      have hle := hres 7 (by norm_num) hdvdD7
      rw [hcof73, hb3eqD] at hle
      norm_num at hle
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((2080 : ℚ) / 1197) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 19 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 19
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 19 ({3, 7} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 19 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((2080 : ℚ) / 1197) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 19 ({3, 7} : Finset ℕ)) (w20Kappa s ({19} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({19} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({19} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({19} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (((2080 : ℚ) / 1197) - w20Fprod (insert 19 ({3, 7} : Finset ℕ)) (w20Kappa s ({19} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (((2080 : ℚ) / 1197) - w20Fprod (insert 19 ({3, 7} : Finset ℕ)) (w20Kappa s ({19} : Finset ℕ)))) ≤ (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((2080 : ℚ) / 1197) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0008
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((2080 : ℝ) / 1197) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((2080 : ℚ) / 1197) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((2080 : ℝ) / 1197))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((2080 : ℝ) / 1197)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((2080 : ℝ) / 1197)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((2080 : ℚ) / 1197) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
  · by_cases hb3 : D.factorization 3 ≤ 1
    · exfalso
      have hcof73 : w8Cofactor D 7 = 23 * 3 ^ D.factorization 3 := by
          have h1 : w8Cofactor D 7 * 7 ^ D.factorization 7 = D :=
            Nat.div_mul_cancel (Nat.ordProj_dvd D 7)
          have h2 : (23 * 3 ^ D.factorization 3) * 7 ^ D.factorization 7 = D := by
            rw [hexpD 7 (haqD 7 (by decide)), hexpD 3 (haqD 3 (by decide)), hDeq]
            nth_rewrite 3 [hprod']
            ring
          exact Nat.mul_right_cancel (m := 7 ^ D.factorization 7) (pow_pos (by norm_num) _) (by rw [h1, h2])
      have hb3eqD : D.factorization 3 = 1 := by
        have hfD3 : 1 ≤ D.factorization 3 := by
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hf3
        omega
      have hle := hres 7 (by norm_num) hdvdD7
      rw [hcof73, hb3eqD] at hle
      norm_num at hle
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((832 : ℚ) / 483) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 23 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 23
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 23 ({3, 7} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 23 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((832 : ℚ) / 483) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 23 ({3, 7} : Finset ℕ)) (w20Kappa s ({23} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({23} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({23} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({23} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (((832 : ℚ) / 483) - w20Fprod (insert 23 ({3, 7} : Finset ℕ)) (w20Kappa s ({23} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (((832 : ℚ) / 483) - w20Fprod (insert 23 ({3, 7} : Finset ℕ)) (w20Kappa s ({23} : Finset ℕ)))) ≤ (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((832 : ℚ) / 483) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0009
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((832 : ℝ) / 483) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((832 : ℚ) / 483) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((832 : ℝ) / 483))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((832 : ℝ) / 483)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((832 : ℝ) / 483)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((832 : ℚ) / 483) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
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
      have htD : (((320 : ℚ) / 203) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 29 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 29
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 29 ({3, 7} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 29 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((320 : ℚ) / 203) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 29 ({3, 7} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3, 29} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3, 29} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3, 29} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (((320 : ℚ) / 203) - w20Fprod (insert 29 ({3, 7} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (((320 : ℚ) / 203) - w20Fprod (insert 29 ({3, 7} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)))) ≤ (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((320 : ℚ) / 203) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0010
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((320 : ℝ) / 203) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((320 : ℚ) / 203) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((320 : ℝ) / 203))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((320 : ℝ) / 203)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((320 : ℝ) / 203)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((320 : ℚ) / 203) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((1040 : ℚ) / 609) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 29 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 29
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 29 ({3, 7} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 29 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((1040 : ℚ) / 609) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 29 ({3, 7} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({29} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({29} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({29} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (((1040 : ℚ) / 609) - w20Fprod (insert 29 ({3, 7} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (((1040 : ℚ) / 609) - w20Fprod (insert 29 ({3, 7} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)))) ≤ (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1040 : ℚ) / 609) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0011
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((1040 : ℝ) / 609) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((1040 : ℚ) / 609) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1040 : ℝ) / 609))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((1040 : ℝ) / 609)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1040 : ℝ) / 609)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1040 : ℚ) / 609) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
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
      have htD : (((1024 : ℚ) / 651) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 31 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 31
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 31 ({3, 7} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 31 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((1024 : ℚ) / 651) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 31 ({3, 7} : Finset ℕ)) (w20Kappa s ({3, 31} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3, 31} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3, 31} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3, 31} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (((1024 : ℚ) / 651) - w20Fprod (insert 31 ({3, 7} : Finset ℕ)) (w20Kappa s ({3, 31} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (((1024 : ℚ) / 651) - w20Fprod (insert 31 ({3, 7} : Finset ℕ)) (w20Kappa s ({3, 31} : Finset ℕ)))) ≤ (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1024 : ℚ) / 651) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0012
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((1024 : ℝ) / 651) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((1024 : ℚ) / 651) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1024 : ℝ) / 651))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((1024 : ℝ) / 651)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1024 : ℝ) / 651)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1024 : ℚ) / 651) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((3328 : ℚ) / 1953) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 31 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 31
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 31 ({3, 7} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 31 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((3328 : ℚ) / 1953) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 31 ({3, 7} : Finset ℕ)) (w20Kappa s ({31} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({31} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({31} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({31} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (((3328 : ℚ) / 1953) - w20Fprod (insert 31 ({3, 7} : Finset ℕ)) (w20Kappa s ({31} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (((3328 : ℚ) / 1953) - w20Fprod (insert 31 ({3, 7} : Finset ℕ)) (w20Kappa s ({31} : Finset ℕ)))) ≤ (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((3328 : ℚ) / 1953) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0013
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((3328 : ℝ) / 1953) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((3328 : ℚ) / 1953) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((3328 : ℝ) / 1953))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((3328 : ℝ) / 1953)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((3328 : ℝ) / 1953)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((3328 : ℚ) / 1953) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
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
      have htD : (((1216 : ℚ) / 777) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 37 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 37
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 37 ({3, 7} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 37 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((1216 : ℚ) / 777) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 37 ({3, 7} : Finset ℕ)) (w20Kappa s ({3, 37} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3, 37} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3, 37} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3, 37} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (((1216 : ℚ) / 777) - w20Fprod (insert 37 ({3, 7} : Finset ℕ)) (w20Kappa s ({3, 37} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (((1216 : ℚ) / 777) - w20Fprod (insert 37 ({3, 7} : Finset ℕ)) (w20Kappa s ({3, 37} : Finset ℕ)))) ≤ (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1216 : ℚ) / 777) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0014
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((1216 : ℝ) / 777) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((1216 : ℚ) / 777) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1216 : ℝ) / 777))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((1216 : ℝ) / 777)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1216 : ℝ) / 777)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1216 : ℚ) / 777) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((3952 : ℚ) / 2331) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 37 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 37
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 37 ({3, 7} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 37 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((3952 : ℚ) / 2331) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 37 ({3, 7} : Finset ℕ)) (w20Kappa s ({37} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({37} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({37} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({37} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (((3952 : ℚ) / 2331) - w20Fprod (insert 37 ({3, 7} : Finset ℕ)) (w20Kappa s ({37} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (((3952 : ℚ) / 2331) - w20Fprod (insert 37 ({3, 7} : Finset ℕ)) (w20Kappa s ({37} : Finset ℕ)))) ≤ (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((3952 : ℚ) / 2331) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0015
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((3952 : ℝ) / 2331) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((3952 : ℚ) / 2331) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((3952 : ℝ) / 2331))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((3952 : ℝ) / 2331)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((3952 : ℝ) / 2331)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((3952 : ℚ) / 2331) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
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
      have htD : (((64 : ℚ) / 41) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 41 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 41
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 41 ({3, 7} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 41 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((64 : ℚ) / 41) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 41 ({3, 7} : Finset ℕ)) (w20Kappa s ({3, 41} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3, 41} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3, 41} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3, 41} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 41) - w20Fprod (insert 41 ({3, 7} : Finset ℕ)) (w20Kappa s ({3, 41} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 41) - w20Fprod (insert 41 ({3, 7} : Finset ℕ)) (w20Kappa s ({3, 41} : Finset ℕ)))) ≤ (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((64 : ℚ) / 41) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0016
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((64 : ℝ) / 41) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((64 : ℚ) / 41) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((64 : ℝ) / 41))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((64 : ℝ) / 41)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((64 : ℝ) / 41)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((64 : ℚ) / 41) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((208 : ℚ) / 123) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 41 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 41
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 41 ({3, 7} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 41 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((208 : ℚ) / 123) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 41 ({3, 7} : Finset ℕ)) (w20Kappa s ({41} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({41} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({41} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({41} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 123) - w20Fprod (insert 41 ({3, 7} : Finset ℕ)) (w20Kappa s ({41} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 123) - w20Fprod (insert 41 ({3, 7} : Finset ℕ)) (w20Kappa s ({41} : Finset ℕ)))) ≤ (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((208 : ℚ) / 123) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0017
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((208 : ℝ) / 123) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((208 : ℚ) / 123) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((208 : ℝ) / 123))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((208 : ℝ) / 123)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((208 : ℝ) / 123)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((208 : ℚ) / 123) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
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
      have htD : (((1408 : ℚ) / 903) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 43 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 43
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 43 ({3, 7} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 43 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((1408 : ℚ) / 903) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 43 ({3, 7} : Finset ℕ)) (w20Kappa s ({3, 43} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3, 43} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3, 43} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3, 43} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (((1408 : ℚ) / 903) - w20Fprod (insert 43 ({3, 7} : Finset ℕ)) (w20Kappa s ({3, 43} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (((1408 : ℚ) / 903) - w20Fprod (insert 43 ({3, 7} : Finset ℕ)) (w20Kappa s ({3, 43} : Finset ℕ)))) ≤ (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1408 : ℚ) / 903) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0018
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((1408 : ℝ) / 903) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((1408 : ℚ) / 903) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1408 : ℝ) / 903))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((1408 : ℝ) / 903)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1408 : ℝ) / 903)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1408 : ℚ) / 903) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((4576 : ℚ) / 2709) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 43 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 43
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 43 ({3, 7} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 43 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((4576 : ℚ) / 2709) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 43 ({3, 7} : Finset ℕ)) (w20Kappa s ({43} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({43} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({43} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({43} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (((4576 : ℚ) / 2709) - w20Fprod (insert 43 ({3, 7} : Finset ℕ)) (w20Kappa s ({43} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (((4576 : ℚ) / 2709) - w20Fprod (insert 43 ({3, 7} : Finset ℕ)) (w20Kappa s ({43} : Finset ℕ)))) ≤ (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((4576 : ℚ) / 2709) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0019
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((4576 : ℝ) / 2709) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((4576 : ℚ) / 2709) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((4576 : ℝ) / 2709))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((4576 : ℝ) / 2709)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((4576 : ℝ) / 2709)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((4576 : ℚ) / 2709) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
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
      have htD : (((512 : ℚ) / 329) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 47 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 47
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 47 ({3, 7} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 47 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((512 : ℚ) / 329) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 47 ({3, 7} : Finset ℕ)) (w20Kappa s ({3, 47} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3, 47} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3, 47} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3, 47} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (((512 : ℚ) / 329) - w20Fprod (insert 47 ({3, 7} : Finset ℕ)) (w20Kappa s ({3, 47} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (((512 : ℚ) / 329) - w20Fprod (insert 47 ({3, 7} : Finset ℕ)) (w20Kappa s ({3, 47} : Finset ℕ)))) ≤ (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((512 : ℚ) / 329) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0020
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((512 : ℝ) / 329) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((512 : ℚ) / 329) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((512 : ℝ) / 329))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((512 : ℝ) / 329)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((512 : ℝ) / 329)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((512 : ℚ) / 329) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((1664 : ℚ) / 987) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 47 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 47
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 47 ({3, 7} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 47 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((1664 : ℚ) / 987) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 47 ({3, 7} : Finset ℕ)) (w20Kappa s ({47} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({47} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({47} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({47} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (((1664 : ℚ) / 987) - w20Fprod (insert 47 ({3, 7} : Finset ℕ)) (w20Kappa s ({47} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (((1664 : ℚ) / 987) - w20Fprod (insert 47 ({3, 7} : Finset ℕ)) (w20Kappa s ({47} : Finset ℕ)))) ≤ (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1664 : ℚ) / 987) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0021
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((1664 : ℝ) / 987) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((1664 : ℚ) / 987) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1664 : ℝ) / 987))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((1664 : ℝ) / 987)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1664 : ℝ) / 987)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1664 : ℚ) / 987) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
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
      have htD : (((576 : ℚ) / 371) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 53 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 53
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 53 ({3, 7} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 53 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((576 : ℚ) / 371) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 53 ({3, 7} : Finset ℕ)) (w20Kappa s ({3, 53} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3, 53} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3, 53} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3, 53} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (((576 : ℚ) / 371) - w20Fprod (insert 53 ({3, 7} : Finset ℕ)) (w20Kappa s ({3, 53} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (((576 : ℚ) / 371) - w20Fprod (insert 53 ({3, 7} : Finset ℕ)) (w20Kappa s ({3, 53} : Finset ℕ)))) ≤ (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((576 : ℚ) / 371) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0022
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((576 : ℝ) / 371) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((576 : ℚ) / 371) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((576 : ℝ) / 371))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((576 : ℝ) / 371)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((576 : ℝ) / 371)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((576 : ℚ) / 371) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((624 : ℚ) / 371) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 53 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 53
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 53 ({3, 7} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 53 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((624 : ℚ) / 371) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 53 ({3, 7} : Finset ℕ)) (w20Kappa s ({53} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({53} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({53} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({53} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (((624 : ℚ) / 371) - w20Fprod (insert 53 ({3, 7} : Finset ℕ)) (w20Kappa s ({53} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (((624 : ℚ) / 371) - w20Fprod (insert 53 ({3, 7} : Finset ℕ)) (w20Kappa s ({53} : Finset ℕ)))) ≤ (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((624 : ℚ) / 371) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0023
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((624 : ℝ) / 371) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((624 : ℚ) / 371) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((624 : ℝ) / 371))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((624 : ℝ) / 371)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((624 : ℝ) / 371)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((624 : ℚ) / 371) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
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
      have htD : (((640 : ℚ) / 413) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 59 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 59
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 59 ({3, 7} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 59 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((640 : ℚ) / 413) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 59 ({3, 7} : Finset ℕ)) (w20Kappa s ({3, 59} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3, 59} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3, 59} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3, 59} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (((640 : ℚ) / 413) - w20Fprod (insert 59 ({3, 7} : Finset ℕ)) (w20Kappa s ({3, 59} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (((640 : ℚ) / 413) - w20Fprod (insert 59 ({3, 7} : Finset ℕ)) (w20Kappa s ({3, 59} : Finset ℕ)))) ≤ (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((640 : ℚ) / 413) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0024
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((640 : ℝ) / 413) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((640 : ℚ) / 413) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((640 : ℝ) / 413))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((640 : ℝ) / 413)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((640 : ℝ) / 413)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((640 : ℚ) / 413) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((2080 : ℚ) / 1239) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 59 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 59
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 59 ({3, 7} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 59 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((2080 : ℚ) / 1239) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 59 ({3, 7} : Finset ℕ)) (w20Kappa s ({59} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({59} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({59} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({59} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (((2080 : ℚ) / 1239) - w20Fprod (insert 59 ({3, 7} : Finset ℕ)) (w20Kappa s ({59} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (((2080 : ℚ) / 1239) - w20Fprod (insert 59 ({3, 7} : Finset ℕ)) (w20Kappa s ({59} : Finset ℕ)))) ≤ (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((2080 : ℚ) / 1239) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0025
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((2080 : ℝ) / 1239) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((2080 : ℚ) / 1239) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((2080 : ℝ) / 1239))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((2080 : ℝ) / 1239)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((2080 : ℝ) / 1239)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((2080 : ℚ) / 1239) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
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
      have htD : (((1984 : ℚ) / 1281) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 61 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 61
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 61 ({3, 7} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 61 then 1 else (if p = 3 then 1 else (if p = 7 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((1984 : ℚ) / 1281) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 61 ({3, 7} : Finset ℕ)) (w20Kappa s ({3, 61} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3, 61} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3, 61} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3, 61} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (((1984 : ℚ) / 1281) - w20Fprod (insert 61 ({3, 7} : Finset ℕ)) (w20Kappa s ({3, 61} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (((1984 : ℚ) / 1281) - w20Fprod (insert 61 ({3, 7} : Finset ℕ)) (w20Kappa s ({3, 61} : Finset ℕ)))) ≤ (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1984 : ℚ) / 1281) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0026
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((1984 : ℝ) / 1281) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((1984 : ℚ) / 1281) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1984 : ℝ) / 1281))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((1984 : ℝ) / 1281)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1984 : ℝ) / 1281)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1984 : ℚ) / 1281) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((6448 : ℚ) / 3843) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 61 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 61
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 7
            rw [hexpD 7 (haqD 7 (by decide))]
            exact hf7)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 61 ({3, 7} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 61 then 1 else (if p = 3 then 2 else (if p = 7 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((6448 : ℚ) / 3843) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({11, 13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 61 ({3, 7} : Finset ℕ)) (w20Kappa s ({61} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({61} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({61} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({61} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (((6448 : ℚ) / 3843) - w20Fprod (insert 61 ({3, 7} : Finset ℕ)) (w20Kappa s ({61} : Finset ℕ)))) ≤
          ∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (((6448 : ℚ) / 3843) - w20Fprod (insert 61 ({3, 7} : Finset ℕ)) (w20Kappa s ({61} : Finset ℕ)))) ≤ (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((6448 : ℚ) / 3843) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0027
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((6448 : ℝ) / 3843) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((6448 : ℚ) / 3843) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((6448 : ℝ) / 3843))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((6448 : ℝ) / 3843)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((6448 : ℝ) / 3843)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((6448 : ℚ) / 3843) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]

set_option maxHeartbeats 6400000 in
theorem w19gapA_qd_6 {M q D D' : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({3, 11} : Finset ℕ)) (hqmem : q ∈ w12QsA) :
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
  have hsuppD : D.primeFactors = insert q ({3, 11} : Finset ℕ) := by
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
  have hR0val : (7 * 13 * 17 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((7 * 13 * 17 : ℕ)).primeFactors = ({7, 13, 17} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 7 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 13 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 17 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 7, 13, 17, 91, 119, 221, 1547} ⊆ ((7 * 13 * 17 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (7 * 13 * 17 : ℕ) ∣ M / D' := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hD'dvdM) (Nat.pos_of_ne_zero hD'0)).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hD'dvdM]
    show ((7 * 13 * 17 : ℕ)).factorization p ≤ M.factorization p - D'.factorization p
    by_cases hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((7 * 13 * 17 : ℕ)).factorization 3 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((7 * 13 * 17 : ℕ)).factorization 7 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 7 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
        have h3 : 1 ≤ M.factorization 7 := (w20_betaA_min7 hβ)
        omega
      · have h1 : ((7 * 13 * 17 : ℕ)).factorization 11 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((7 * 13 * 17 : ℕ)).factorization 13 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 13 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
        have h3 : 1 ≤ M.factorization 13 := (w20_betaA_min13 hβ)
        omega
      · have h1 : ((7 * 13 * 17 : ℕ)).factorization 17 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 17 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
        have h3 : 1 ≤ M.factorization 17 := (w20_betaA_min17 hβ)
        omega
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp7 : p ≠ 7 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp13 : p ≠ 13 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((7 * 13 * 17 : ℕ)).factorization p = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp7, hp11, hp13, hp17]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (7 * 13 * 17 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((7 * 13 * 17 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
    rw [hR0pf] at h1
    have h2 : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpD, hDne⟩
    rw [hsuppD] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h <;> first | (subst h; simp at hqPV) | norm_num at h
  have hR0dvdMq : (7 * 13 * 17 : ℕ) ∣ (M * q) / D := by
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
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  have hpart : ∀ c : ℕ, (∑ e ∈ D.divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
      (∑ e ∈ D.divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) = I D :=
    fun c => w20_sum_inv_split hD0 c
  have hfamQD : (D : ℚ) * (∑ s ∈ ((7 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi (M * q) (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := (M * q)) (D := D) (R0 := (7 * 13 * 17 : ℕ)) (X := D) (mul_ne_zero hMne hq.ne_zero) hDne hDdvdMq hR0dvdMq (by norm_num) hdisj
    have h2 : (∑ s ∈ ((7 * 13 * 17 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((7 * 13 * 17 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((7 * 13 * 17 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((7 * 13 * 17 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((7 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((7 * 13 * 17 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) - (D : ℚ) * I D := by
      rw [← hsplit]
      ring
    linarith [h, h4, hσ]
  have hprod' : D' = 3 ^ D'.factorization 3 * 11 ^ D'.factorization 11 := by
    have h := Nat.prod_primeFactors_pow_factorization hD'0
    rw [hS', Finset.prod_pair (by norm_num)] at h
    exact h
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · by_cases hb3 : D.factorization 3 ≤ 1
    · exfalso
      have hcof113 : w8Cofactor D 11 = 5 * 3 ^ D.factorization 3 := by
          have h1 : w8Cofactor D 11 * 11 ^ D.factorization 11 = D :=
            Nat.div_mul_cancel (Nat.ordProj_dvd D 11)
          have h2 : (5 * 3 ^ D.factorization 3) * 11 ^ D.factorization 11 = D := by
            rw [hexpD 11 (haqD 11 (by decide)), hexpD 3 (haqD 3 (by decide)), hDeq]
            nth_rewrite 3 [hprod']
            ring
          exact Nat.mul_right_cancel (m := 11 ^ D.factorization 11) (pow_pos (by norm_num) _) (by rw [h1, h2])
      have hb3eqD : D.factorization 3 = 1 := by
        have hfD3 : 1 ≤ D.factorization 3 := by
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hf3
        omega
      have hle := hres 11 (by norm_num) hdvdD11
      rw [hcof113, hb3eqD] at hle
      norm_num at hle
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have hcof113 : w8Cofactor D 11 = 5 * 3 ^ D.factorization 3 := by
        have h1 : w8Cofactor D 11 * 11 ^ D.factorization 11 = D :=
          Nat.div_mul_cancel (Nat.ordProj_dvd D 11)
        have h2 : (5 * 3 ^ D.factorization 3) * 11 ^ D.factorization 11 = D := by
          rw [hexpD 11 (haqD 11 (by decide)), hexpD 3 (haqD 3 (by decide)), hDeq]
          nth_rewrite 3 [hprod']
          ring
        exact Nat.mul_right_cancel (m := 11 ^ D.factorization 11) (pow_pos (by norm_num) _) (by rw [h1, h2])
      have hfL3 : 3 ≤ D'.factorization 3 := by
        have hle := hres 11 (by norm_num) hdvdD11
        rw [hcof113, hexpD 3 (haqD 3 (by decide))] at hle
        by_contra hc
        have hc1 : D'.factorization 3 ≤ 2 := by omega
        have h4 : 3 ^ D'.factorization 3 ≤ 3 ^ 2 := pow_le_pow_right₀ (by norm_num) hc1
        have hlt : 5 * 3 ^ 2 < 12 * 11 := by norm_num
        have hle2 : 5 * 3 ^ D'.factorization 3 ≤ 5 * 3 ^ 2 := Nat.mul_le_mul_left _ h4
        omega
      have htD : (((64 : ℚ) / 33) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 5 then 1 else (if p = 3 then 3 else (if p = 11 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 5
            exact le_of_eq hbq.symm
          · show (3 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 5 ({3, 11} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 5 then 1 else (if p = 3 then 3 else (if p = 11 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((64 : ℚ) / 33) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 5 ({3, 11} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({5} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 5 ≤ w20Kappa 7 ({5} : Finset ℕ) 5
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 5 ≤ D.factorization 5 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 5
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({5} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 7 ({5} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({5} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 5 ≤ w20Kappa 13 ({5} : Finset ℕ) 5
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 5 ≤ D.factorization 5 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 5
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 13 ({5} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 ({5} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({5} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
          · show e.factorization 11 ≤ w20Kappa 17 ({5} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 33) - w20Fprod (insert 5 ({3, 11} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 33) - w20Fprod (insert 5 ({3, 11} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)))) ≤ (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((64 : ℚ) / 33) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0028
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((64 : ℝ) / 33) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((64 : ℚ) / 33) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((64 : ℝ) / 33))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((64 : ℝ) / 33)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((64 : ℝ) / 33)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((64 : ℚ) / 33) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
  · by_cases hb3 : D.factorization 3 ≤ 1
    · exfalso
      have hcof113 : w8Cofactor D 11 = 19 * 3 ^ D.factorization 3 := by
          have h1 : w8Cofactor D 11 * 11 ^ D.factorization 11 = D :=
            Nat.div_mul_cancel (Nat.ordProj_dvd D 11)
          have h2 : (19 * 3 ^ D.factorization 3) * 11 ^ D.factorization 11 = D := by
            rw [hexpD 11 (haqD 11 (by decide)), hexpD 3 (haqD 3 (by decide)), hDeq]
            nth_rewrite 3 [hprod']
            ring
          exact Nat.mul_right_cancel (m := 11 ^ D.factorization 11) (pow_pos (by norm_num) _) (by rw [h1, h2])
      have hb3eqD : D.factorization 3 = 1 := by
        have hfD3 : 1 ≤ D.factorization 3 := by
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hf3
        omega
      have hle := hres 11 (by norm_num) hdvdD11
      rw [hcof113, hb3eqD] at hle
      norm_num at hle
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((1040 : ℚ) / 627) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 19 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 19
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 19 ({3, 11} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 19 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((1040 : ℚ) / 627) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 19 ({3, 11} : Finset ℕ)) (w20Kappa s ({19} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({19} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({19} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({19} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (((1040 : ℚ) / 627) - w20Fprod (insert 19 ({3, 11} : Finset ℕ)) (w20Kappa s ({19} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (((1040 : ℚ) / 627) - w20Fprod (insert 19 ({3, 11} : Finset ℕ)) (w20Kappa s ({19} : Finset ℕ)))) ≤ (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1040 : ℚ) / 627) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0029
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((1040 : ℝ) / 627) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((1040 : ℚ) / 627) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1040 : ℝ) / 627))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((1040 : ℝ) / 627)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1040 : ℝ) / 627)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1040 : ℚ) / 627) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
  · by_cases hb3 : D.factorization 3 ≤ 1
    · exfalso
      have hcof113 : w8Cofactor D 11 = 23 * 3 ^ D.factorization 3 := by
          have h1 : w8Cofactor D 11 * 11 ^ D.factorization 11 = D :=
            Nat.div_mul_cancel (Nat.ordProj_dvd D 11)
          have h2 : (23 * 3 ^ D.factorization 3) * 11 ^ D.factorization 11 = D := by
            rw [hexpD 11 (haqD 11 (by decide)), hexpD 3 (haqD 3 (by decide)), hDeq]
            nth_rewrite 3 [hprod']
            ring
          exact Nat.mul_right_cancel (m := 11 ^ D.factorization 11) (pow_pos (by norm_num) _) (by rw [h1, h2])
      have hb3eqD : D.factorization 3 = 1 := by
        have hfD3 : 1 ≤ D.factorization 3 := by
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hf3
        omega
      have hle := hres 11 (by norm_num) hdvdD11
      rw [hcof113, hb3eqD] at hle
      norm_num at hle
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((416 : ℚ) / 253) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 23 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 23
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 23 ({3, 11} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 23 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((416 : ℚ) / 253) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 23 ({3, 11} : Finset ℕ)) (w20Kappa s ({23} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({23} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({23} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({23} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 253) - w20Fprod (insert 23 ({3, 11} : Finset ℕ)) (w20Kappa s ({23} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 253) - w20Fprod (insert 23 ({3, 11} : Finset ℕ)) (w20Kappa s ({23} : Finset ℕ)))) ≤ (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((416 : ℚ) / 253) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0030
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((416 : ℝ) / 253) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((416 : ℚ) / 253) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((416 : ℝ) / 253))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((416 : ℝ) / 253)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((416 : ℝ) / 253)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((416 : ℚ) / 253) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
  · by_cases hb3 : D.factorization 3 ≤ 1
    · exfalso
      have hcof113 : w8Cofactor D 11 = 29 * 3 ^ D.factorization 3 := by
          have h1 : w8Cofactor D 11 * 11 ^ D.factorization 11 = D :=
            Nat.div_mul_cancel (Nat.ordProj_dvd D 11)
          have h2 : (29 * 3 ^ D.factorization 3) * 11 ^ D.factorization 11 = D := by
            rw [hexpD 11 (haqD 11 (by decide)), hexpD 3 (haqD 3 (by decide)), hDeq]
            nth_rewrite 3 [hprod']
            ring
          exact Nat.mul_right_cancel (m := 11 ^ D.factorization 11) (pow_pos (by norm_num) _) (by rw [h1, h2])
      have hb3eqD : D.factorization 3 = 1 := by
        have hfD3 : 1 ≤ D.factorization 3 := by
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hf3
        omega
      have hle := hres 11 (by norm_num) hdvdD11
      rw [hcof113, hb3eqD] at hle
      norm_num at hle
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((520 : ℚ) / 319) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 29 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 29
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 29 ({3, 11} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 29 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((520 : ℚ) / 319) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 29 ({3, 11} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({29} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({29} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({29} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (((520 : ℚ) / 319) - w20Fprod (insert 29 ({3, 11} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (((520 : ℚ) / 319) - w20Fprod (insert 29 ({3, 11} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)))) ≤ (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((520 : ℚ) / 319) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0031
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((520 : ℝ) / 319) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((520 : ℚ) / 319) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((520 : ℝ) / 319))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((520 : ℝ) / 319)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((520 : ℝ) / 319)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((520 : ℚ) / 319) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
  · by_cases hb3 : D.factorization 3 ≤ 1
    · exfalso
      have hcof113 : w8Cofactor D 11 = 31 * 3 ^ D.factorization 3 := by
          have h1 : w8Cofactor D 11 * 11 ^ D.factorization 11 = D :=
            Nat.div_mul_cancel (Nat.ordProj_dvd D 11)
          have h2 : (31 * 3 ^ D.factorization 3) * 11 ^ D.factorization 11 = D := by
            rw [hexpD 11 (haqD 11 (by decide)), hexpD 3 (haqD 3 (by decide)), hDeq]
            nth_rewrite 3 [hprod']
            ring
          exact Nat.mul_right_cancel (m := 11 ^ D.factorization 11) (pow_pos (by norm_num) _) (by rw [h1, h2])
      have hb3eqD : D.factorization 3 = 1 := by
        have hfD3 : 1 ≤ D.factorization 3 := by
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hf3
        omega
      have hle := hres 11 (by norm_num) hdvdD11
      rw [hcof113, hb3eqD] at hle
      norm_num at hle
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((1664 : ℚ) / 1023) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 31 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 31
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 31 ({3, 11} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 31 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((1664 : ℚ) / 1023) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 31 ({3, 11} : Finset ℕ)) (w20Kappa s ({31} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({31} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({31} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({31} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (((1664 : ℚ) / 1023) - w20Fprod (insert 31 ({3, 11} : Finset ℕ)) (w20Kappa s ({31} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (((1664 : ℚ) / 1023) - w20Fprod (insert 31 ({3, 11} : Finset ℕ)) (w20Kappa s ({31} : Finset ℕ)))) ≤ (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1664 : ℚ) / 1023) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0032
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((1664 : ℝ) / 1023) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((1664 : ℚ) / 1023) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1664 : ℝ) / 1023))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((1664 : ℝ) / 1023)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1664 : ℝ) / 1023)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1664 : ℚ) / 1023) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
  · by_cases hb3 : D.factorization 3 ≤ 1
    · exfalso
      have hcof113 : w8Cofactor D 11 = 37 * 3 ^ D.factorization 3 := by
          have h1 : w8Cofactor D 11 * 11 ^ D.factorization 11 = D :=
            Nat.div_mul_cancel (Nat.ordProj_dvd D 11)
          have h2 : (37 * 3 ^ D.factorization 3) * 11 ^ D.factorization 11 = D := by
            rw [hexpD 11 (haqD 11 (by decide)), hexpD 3 (haqD 3 (by decide)), hDeq]
            nth_rewrite 3 [hprod']
            ring
          exact Nat.mul_right_cancel (m := 11 ^ D.factorization 11) (pow_pos (by norm_num) _) (by rw [h1, h2])
      have hb3eqD : D.factorization 3 = 1 := by
        have hfD3 : 1 ≤ D.factorization 3 := by
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hf3
        omega
      have hle := hres 11 (by norm_num) hdvdD11
      rw [hcof113, hb3eqD] at hle
      norm_num at hle
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((1976 : ℚ) / 1221) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 37 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 37
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 37 ({3, 11} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 37 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((1976 : ℚ) / 1221) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 37 ({3, 11} : Finset ℕ)) (w20Kappa s ({37} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({37} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({37} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({37} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (((1976 : ℚ) / 1221) - w20Fprod (insert 37 ({3, 11} : Finset ℕ)) (w20Kappa s ({37} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (((1976 : ℚ) / 1221) - w20Fprod (insert 37 ({3, 11} : Finset ℕ)) (w20Kappa s ({37} : Finset ℕ)))) ≤ (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1976 : ℚ) / 1221) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0033
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((1976 : ℝ) / 1221) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((1976 : ℚ) / 1221) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1976 : ℝ) / 1221))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((1976 : ℝ) / 1221)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1976 : ℝ) / 1221)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1976 : ℚ) / 1221) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
  · by_cases hb3 : D.factorization 3 ≤ 1
    · exfalso
      have hcof113 : w8Cofactor D 11 = 41 * 3 ^ D.factorization 3 := by
          have h1 : w8Cofactor D 11 * 11 ^ D.factorization 11 = D :=
            Nat.div_mul_cancel (Nat.ordProj_dvd D 11)
          have h2 : (41 * 3 ^ D.factorization 3) * 11 ^ D.factorization 11 = D := by
            rw [hexpD 11 (haqD 11 (by decide)), hexpD 3 (haqD 3 (by decide)), hDeq]
            nth_rewrite 3 [hprod']
            ring
          exact Nat.mul_right_cancel (m := 11 ^ D.factorization 11) (pow_pos (by norm_num) _) (by rw [h1, h2])
      have hb3eqD : D.factorization 3 = 1 := by
        have hfD3 : 1 ≤ D.factorization 3 := by
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hf3
        omega
      have hle := hres 11 (by norm_num) hdvdD11
      rw [hcof113, hb3eqD] at hle
      norm_num at hle
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((728 : ℚ) / 451) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 41 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 41
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 41 ({3, 11} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 41 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((728 : ℚ) / 451) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 41 ({3, 11} : Finset ℕ)) (w20Kappa s ({41} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({41} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({41} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({41} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (((728 : ℚ) / 451) - w20Fprod (insert 41 ({3, 11} : Finset ℕ)) (w20Kappa s ({41} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (((728 : ℚ) / 451) - w20Fprod (insert 41 ({3, 11} : Finset ℕ)) (w20Kappa s ({41} : Finset ℕ)))) ≤ (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((728 : ℚ) / 451) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0034
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((728 : ℝ) / 451) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((728 : ℚ) / 451) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((728 : ℝ) / 451))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((728 : ℝ) / 451)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((728 : ℝ) / 451)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((728 : ℚ) / 451) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
  · by_cases hb3 : D.factorization 3 ≤ 1
    · exfalso
      have hcof113 : w8Cofactor D 11 = 43 * 3 ^ D.factorization 3 := by
          have h1 : w8Cofactor D 11 * 11 ^ D.factorization 11 = D :=
            Nat.div_mul_cancel (Nat.ordProj_dvd D 11)
          have h2 : (43 * 3 ^ D.factorization 3) * 11 ^ D.factorization 11 = D := by
            rw [hexpD 11 (haqD 11 (by decide)), hexpD 3 (haqD 3 (by decide)), hDeq]
            nth_rewrite 3 [hprod']
            ring
          exact Nat.mul_right_cancel (m := 11 ^ D.factorization 11) (pow_pos (by norm_num) _) (by rw [h1, h2])
      have hb3eqD : D.factorization 3 = 1 := by
        have hfD3 : 1 ≤ D.factorization 3 := by
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hf3
        omega
      have hle := hres 11 (by norm_num) hdvdD11
      rw [hcof113, hb3eqD] at hle
      norm_num at hle
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((208 : ℚ) / 129) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 43 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 43
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 43 ({3, 11} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 43 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((208 : ℚ) / 129) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 43 ({3, 11} : Finset ℕ)) (w20Kappa s ({43} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({43} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({43} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({43} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 129) - w20Fprod (insert 43 ({3, 11} : Finset ℕ)) (w20Kappa s ({43} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (((208 : ℚ) / 129) - w20Fprod (insert 43 ({3, 11} : Finset ℕ)) (w20Kappa s ({43} : Finset ℕ)))) ≤ (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((208 : ℚ) / 129) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0035
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((208 : ℝ) / 129) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((208 : ℚ) / 129) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((208 : ℝ) / 129))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((208 : ℝ) / 129)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((208 : ℝ) / 129)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((208 : ℚ) / 129) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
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
      have htD : (((768 : ℚ) / 517) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 47 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 47
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 47 ({3, 11} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 47 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((768 : ℚ) / 517) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 47 ({3, 11} : Finset ℕ)) (w20Kappa s ({3, 47} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3, 47} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3, 47} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3, 47} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (((768 : ℚ) / 517) - w20Fprod (insert 47 ({3, 11} : Finset ℕ)) (w20Kappa s ({3, 47} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (((768 : ℚ) / 517) - w20Fprod (insert 47 ({3, 11} : Finset ℕ)) (w20Kappa s ({3, 47} : Finset ℕ)))) ≤ (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((768 : ℚ) / 517) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0036
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((768 : ℝ) / 517) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((768 : ℚ) / 517) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((768 : ℝ) / 517))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((768 : ℝ) / 517)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((768 : ℝ) / 517)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((768 : ℚ) / 517) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((832 : ℚ) / 517) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 47 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 47
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 47 ({3, 11} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 47 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((832 : ℚ) / 517) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 47 ({3, 11} : Finset ℕ)) (w20Kappa s ({47} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({47} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({47} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({47} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (((832 : ℚ) / 517) - w20Fprod (insert 47 ({3, 11} : Finset ℕ)) (w20Kappa s ({47} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (((832 : ℚ) / 517) - w20Fprod (insert 47 ({3, 11} : Finset ℕ)) (w20Kappa s ({47} : Finset ℕ)))) ≤ (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((832 : ℚ) / 517) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0037
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((832 : ℝ) / 517) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((832 : ℚ) / 517) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((832 : ℝ) / 517))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((832 : ℝ) / 517)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((832 : ℝ) / 517)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((832 : ℚ) / 517) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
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
      have htD : (((864 : ℚ) / 583) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 53 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 53
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 53 ({3, 11} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 53 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((864 : ℚ) / 583) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 53 ({3, 11} : Finset ℕ)) (w20Kappa s ({3, 53} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3, 53} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3, 53} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3, 53} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (((864 : ℚ) / 583) - w20Fprod (insert 53 ({3, 11} : Finset ℕ)) (w20Kappa s ({3, 53} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (((864 : ℚ) / 583) - w20Fprod (insert 53 ({3, 11} : Finset ℕ)) (w20Kappa s ({3, 53} : Finset ℕ)))) ≤ (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((864 : ℚ) / 583) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0038
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((864 : ℝ) / 583) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((864 : ℚ) / 583) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((864 : ℝ) / 583))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((864 : ℝ) / 583)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((864 : ℝ) / 583)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((864 : ℚ) / 583) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((936 : ℚ) / 583) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 53 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 53
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 53 ({3, 11} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 53 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((936 : ℚ) / 583) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 53 ({3, 11} : Finset ℕ)) (w20Kappa s ({53} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({53} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({53} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({53} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (((936 : ℚ) / 583) - w20Fprod (insert 53 ({3, 11} : Finset ℕ)) (w20Kappa s ({53} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (((936 : ℚ) / 583) - w20Fprod (insert 53 ({3, 11} : Finset ℕ)) (w20Kappa s ({53} : Finset ℕ)))) ≤ (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((936 : ℚ) / 583) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0039
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((936 : ℝ) / 583) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((936 : ℚ) / 583) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((936 : ℝ) / 583))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((936 : ℝ) / 583)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((936 : ℝ) / 583)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((936 : ℚ) / 583) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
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
      have htD : (((960 : ℚ) / 649) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 59 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 59
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 59 ({3, 11} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 59 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((960 : ℚ) / 649) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 59 ({3, 11} : Finset ℕ)) (w20Kappa s ({3, 59} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3, 59} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3, 59} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3, 59} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (((960 : ℚ) / 649) - w20Fprod (insert 59 ({3, 11} : Finset ℕ)) (w20Kappa s ({3, 59} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (((960 : ℚ) / 649) - w20Fprod (insert 59 ({3, 11} : Finset ℕ)) (w20Kappa s ({3, 59} : Finset ℕ)))) ≤ (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((960 : ℚ) / 649) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0040
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((960 : ℝ) / 649) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((960 : ℚ) / 649) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((960 : ℝ) / 649))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((960 : ℝ) / 649)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((960 : ℝ) / 649)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((960 : ℚ) / 649) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((1040 : ℚ) / 649) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 59 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 59
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 59 ({3, 11} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 59 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((1040 : ℚ) / 649) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 59 ({3, 11} : Finset ℕ)) (w20Kappa s ({59} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({59} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({59} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({59} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (((1040 : ℚ) / 649) - w20Fprod (insert 59 ({3, 11} : Finset ℕ)) (w20Kappa s ({59} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (((1040 : ℚ) / 649) - w20Fprod (insert 59 ({3, 11} : Finset ℕ)) (w20Kappa s ({59} : Finset ℕ)))) ≤ (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1040 : ℚ) / 649) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0041
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((1040 : ℝ) / 649) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((1040 : ℚ) / 649) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1040 : ℝ) / 649))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((1040 : ℝ) / 649)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1040 : ℝ) / 649)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1040 : ℚ) / 649) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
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
      have htD : (((992 : ℚ) / 671) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 61 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 61
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 61 ({3, 11} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 61 then 1 else (if p = 3 then 1 else (if p = 11 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((992 : ℚ) / 671) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 61 ({3, 11} : Finset ℕ)) (w20Kappa s ({3, 61} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3, 61} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3, 61} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3, 61} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (((992 : ℚ) / 671) - w20Fprod (insert 61 ({3, 11} : Finset ℕ)) (w20Kappa s ({3, 61} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (((992 : ℚ) / 671) - w20Fprod (insert 61 ({3, 11} : Finset ℕ)) (w20Kappa s ({3, 61} : Finset ℕ)))) ≤ (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((992 : ℚ) / 671) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0042
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((992 : ℝ) / 671) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((992 : ℚ) / 671) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((992 : ℝ) / 671))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((992 : ℝ) / 671)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((992 : ℝ) / 671)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((992 : ℚ) / 671) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((3224 : ℚ) / 2013) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 61 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 61
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 11
            rw [hexpD 11 (haqD 11 (by decide))]
            exact hf11)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 61 ({3, 11} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 61 then 1 else (if p = 3 then 2 else (if p = 11 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((3224 : ℚ) / 2013) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 61 ({3, 11} : Finset ℕ)) (w20Kappa s ({61} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({61} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({61} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({61} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (((3224 : ℚ) / 2013) - w20Fprod (insert 61 ({3, 11} : Finset ℕ)) (w20Kappa s ({61} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (((3224 : ℚ) / 2013) - w20Fprod (insert 61 ({3, 11} : Finset ℕ)) (w20Kappa s ({61} : Finset ℕ)))) ≤ (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((3224 : ℚ) / 2013) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0043
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((3224 : ℝ) / 2013) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((3224 : ℚ) / 2013) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((3224 : ℝ) / 2013))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((3224 : ℝ) / 2013)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((3224 : ℝ) / 2013)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((3224 : ℚ) / 2013) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]

set_option maxHeartbeats 6400000 in
theorem w19gapA_qd_7 {M q D D' : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hDeq : D = q * D')
    (hS' : D'.primeFactors = ({3, 13} : Finset ℕ)) (hqmem : q ∈ w12QsA) :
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
  have hsuppD : D.primeFactors = insert q ({3, 13} : Finset ℕ) := by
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
  have hR0val : (7 * 11 * 17 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((7 * 11 * 17 : ℕ)).primeFactors = ({7, 11, 17} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 7 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 11 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 17 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 7, 11, 17, 77, 119, 187, 1309} ⊆ ((7 * 11 * 17 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (7 * 11 * 17 : ℕ) ∣ M / D' := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hD'dvdM) (Nat.pos_of_ne_zero hD'0)).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hD'dvdM]
    show ((7 * 11 * 17 : ℕ)).factorization p ≤ M.factorization p - D'.factorization p
    by_cases hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((7 * 11 * 17 : ℕ)).factorization 3 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((7 * 11 * 17 : ℕ)).factorization 7 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 7 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
        have h3 : 1 ≤ M.factorization 7 := (w20_betaA_min7 hβ)
        omega
      · have h1 : ((7 * 11 * 17 : ℕ)).factorization 11 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 11 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
        have h3 : 1 ≤ M.factorization 11 := (w20_betaA_min11 hβ)
        omega
      · have h1 : ((7 * 11 * 17 : ℕ)).factorization 13 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((7 * 11 * 17 : ℕ)).factorization 17 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D'.factorization 17 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS']; decide)
        have h3 : 1 ≤ M.factorization 17 := (w20_betaA_min17 hβ)
        omega
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp7 : p ≠ 7 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp13 : p ≠ 13 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((7 * 11 * 17 : ℕ)).factorization p = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp7, hp11, hp13, hp17]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (7 * 11 * 17 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((7 * 11 * 17 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
    rw [hR0pf] at h1
    have h2 : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpD, hDne⟩
    rw [hsuppD] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h <;> first | (subst h; simp at hqPV) | norm_num at h
  have hR0dvdMq : (7 * 11 * 17 : ℕ) ∣ (M * q) / D := by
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
  have hfamQD : (D : ℚ) * (∑ s ∈ ((7 * 11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi (M * q) (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := (M * q)) (D := D) (R0 := (7 * 11 * 17 : ℕ)) (X := D) (mul_ne_zero hMne hq.ne_zero) hDne hDdvdMq hR0dvdMq (by norm_num) hdisj
    have h2 : (∑ s ∈ ((7 * 11 * 17 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((7 * 11 * 17 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((7 * 11 * 17 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((7 * 11 * 17 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((7 * 11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((7 * 11 * 17 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) - (D : ℚ) * I D := by
      rw [← hsplit]
      ring
    linarith [h, h4, hσ]
  have hprod' : D' = 3 ^ D'.factorization 3 * 13 ^ D'.factorization 13 := by
    have h := Nat.prod_primeFactors_pow_factorization hD'0
    rw [hS', Finset.prod_pair (by norm_num)] at h
    exact h
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · by_cases hb3 : D.factorization 3 ≤ 1
    · exfalso
      have hcof133 : w8Cofactor D 13 = 5 * 3 ^ D.factorization 3 := by
          have h1 : w8Cofactor D 13 * 13 ^ D.factorization 13 = D :=
            Nat.div_mul_cancel (Nat.ordProj_dvd D 13)
          have h2 : (5 * 3 ^ D.factorization 3) * 13 ^ D.factorization 13 = D := by
            rw [hexpD 13 (haqD 13 (by decide)), hexpD 3 (haqD 3 (by decide)), hDeq]
            nth_rewrite 3 [hprod']
            ring
          exact Nat.mul_right_cancel (m := 13 ^ D.factorization 13) (pow_pos (by norm_num) _) (by rw [h1, h2])
      have hb3eqD : D.factorization 3 = 1 := by
        have hfD3 : 1 ≤ D.factorization 3 := by
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hf3
        omega
      have hle := hres 13 (by norm_num) hdvdD13
      rw [hcof133, hb3eqD] at hle
      norm_num at hle
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have hcof133 : w8Cofactor D 13 = 5 * 3 ^ D.factorization 3 := by
        have h1 : w8Cofactor D 13 * 13 ^ D.factorization 13 = D :=
          Nat.div_mul_cancel (Nat.ordProj_dvd D 13)
        have h2 : (5 * 3 ^ D.factorization 3) * 13 ^ D.factorization 13 = D := by
          rw [hexpD 13 (haqD 13 (by decide)), hexpD 3 (haqD 3 (by decide)), hDeq]
          nth_rewrite 3 [hprod']
          ring
        exact Nat.mul_right_cancel (m := 13 ^ D.factorization 13) (pow_pos (by norm_num) _) (by rw [h1, h2])
      have hfL3 : 4 ≤ D'.factorization 3 := by
        have hle := hres 13 (by norm_num) hdvdD13
        rw [hcof133, hexpD 3 (haqD 3 (by decide))] at hle
        by_contra hc
        have hc1 : D'.factorization 3 ≤ 3 := by omega
        have h4 : 3 ^ D'.factorization 3 ≤ 3 ^ 3 := pow_le_pow_right₀ (by norm_num) hc1
        have hlt : 5 * 3 ^ 3 < 12 * 13 := by norm_num
        have hle2 : 5 * 3 ^ D'.factorization 3 ≤ 5 * 3 ^ 3 := Nat.mul_le_mul_left _ h4
        omega
      have htD : (((3388 : ℚ) / 1755) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 5 then 1 else (if p = 3 then 4 else (if p = 13 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 5
            exact le_of_eq hbq.symm
          · show (4 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 5 ({3, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 5 then 1 else (if p = 3 then 4 else (if p = 13 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((3388 : ℚ) / 1755) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 11, 17, 77} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 5 ({3, 13} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({5} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 5 ≤ w20Kappa 7 ({5} : Finset ℕ) 5
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 5 ≤ D.factorization 5 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 5
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 7 ({5} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 7 ({5} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({5} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
          · show e.factorization 13 ≤ w20Kappa 11 ({5} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({5} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
          · show e.factorization 13 ≤ w20Kappa 17 ({5} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 77) (C := ({5} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 5 ≤ w20Kappa 77 ({5} : Finset ℕ) 5
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 5 ≤ D.factorization 5 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 5
              rw [hbq] at hle3
              exact hle3
            · exact w20_exp_le_log hq (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 3 ≤ w20Kappa 77 ({5} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 77 ({5} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 11, 17, 77} : Finset ℕ), (s : ℚ) * (((3388 : ℚ) / 1755) - w20Fprod (insert 5 ({3, 13} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 11, 17, 77} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11, 17, 77} : Finset ℕ), (s : ℚ) * (((3388 : ℚ) / 1755) - w20Fprod (insert 5 ({3, 13} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)))) ≤ (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 11, 17, 77} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((3388 : ℚ) / 1755) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0044
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((3388 : ℝ) / 1755) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((3388 : ℚ) / 1755) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((3388 : ℝ) / 1755))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((3388 : ℝ) / 1755)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((3388 : ℝ) / 1755)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((3388 : ℚ) / 1755) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
  · by_cases hb3 : D.factorization 3 ≤ 1
    · exfalso
      have hcof133 : w8Cofactor D 13 = 19 * 3 ^ D.factorization 3 := by
          have h1 : w8Cofactor D 13 * 13 ^ D.factorization 13 = D :=
            Nat.div_mul_cancel (Nat.ordProj_dvd D 13)
          have h2 : (19 * 3 ^ D.factorization 3) * 13 ^ D.factorization 13 = D := by
            rw [hexpD 13 (haqD 13 (by decide)), hexpD 3 (haqD 3 (by decide)), hDeq]
            nth_rewrite 3 [hprod']
            ring
          exact Nat.mul_right_cancel (m := 13 ^ D.factorization 13) (pow_pos (by norm_num) _) (by rw [h1, h2])
      have hb3eqD : D.factorization 3 = 1 := by
        have hfD3 : 1 ≤ D.factorization 3 := by
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hf3
        omega
      have hle := hres 13 (by norm_num) hdvdD13
      rw [hcof133, hb3eqD] at hle
      norm_num at hle
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((280 : ℚ) / 171) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 19 then 1 else (if p = 3 then 2 else (if p = 13 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 19
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 19 ({3, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 19 then 1 else (if p = 3 then 2 else (if p = 13 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((280 : ℚ) / 171) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 19 ({3, 13} : Finset ℕ)) (w20Kappa s ({19} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({19} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
          · show e.factorization 13 ≤ w20Kappa 7 ({19} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({19} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
          rcases hpS with rfl | rfl | rfl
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
          · show e.factorization 13 ≤ w20Kappa 17 ({19} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (((280 : ℚ) / 171) - w20Fprod (insert 19 ({3, 13} : Finset ℕ)) (w20Kappa s ({19} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (((280 : ℚ) / 171) - w20Fprod (insert 19 ({3, 13} : Finset ℕ)) (w20Kappa s ({19} : Finset ℕ)))) ≤ (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((280 : ℚ) / 171) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0045
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((280 : ℝ) / 171) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((280 : ℚ) / 171) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((280 : ℝ) / 171))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((280 : ℝ) / 171)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((280 : ℝ) / 171)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((280 : ℚ) / 171) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
  · by_cases hb3 : D.factorization 3 ≤ 1
    · exfalso
      have hcof133 : w8Cofactor D 13 = 23 * 3 ^ D.factorization 3 := by
          have h1 : w8Cofactor D 13 * 13 ^ D.factorization 13 = D :=
            Nat.div_mul_cancel (Nat.ordProj_dvd D 13)
          have h2 : (23 * 3 ^ D.factorization 3) * 13 ^ D.factorization 13 = D := by
            rw [hexpD 13 (haqD 13 (by decide)), hexpD 3 (haqD 3 (by decide)), hDeq]
            nth_rewrite 3 [hprod']
            ring
          exact Nat.mul_right_cancel (m := 13 ^ D.factorization 13) (pow_pos (by norm_num) _) (by rw [h1, h2])
      have hb3eqD : D.factorization 3 = 1 := by
        have hfD3 : 1 ≤ D.factorization 3 := by
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hf3
        omega
      have hle := hres 13 (by norm_num) hdvdD13
      rw [hcof133, hb3eqD] at hle
      norm_num at hle
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((112 : ℚ) / 69) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 23 then 1 else (if p = 3 then 2 else (if p = 13 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 23
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 23 ({3, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 23 then 1 else (if p = 3 then 2 else (if p = 13 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((112 : ℚ) / 69) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 23 ({3, 13} : Finset ℕ)) (w20Kappa s ({23} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({23} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
          · show e.factorization 13 ≤ w20Kappa 7 ({23} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({23} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
          rcases hpS with rfl | rfl | rfl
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
          · show e.factorization 13 ≤ w20Kappa 17 ({23} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (((112 : ℚ) / 69) - w20Fprod (insert 23 ({3, 13} : Finset ℕ)) (w20Kappa s ({23} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (((112 : ℚ) / 69) - w20Fprod (insert 23 ({3, 13} : Finset ℕ)) (w20Kappa s ({23} : Finset ℕ)))) ≤ (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((112 : ℚ) / 69) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0046
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((112 : ℝ) / 69) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((112 : ℚ) / 69) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((112 : ℝ) / 69))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((112 : ℝ) / 69)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((112 : ℝ) / 69)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((112 : ℚ) / 69) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
  · by_cases hb3 : D.factorization 3 ≤ 1
    · exfalso
      have hcof133 : w8Cofactor D 13 = 29 * 3 ^ D.factorization 3 := by
          have h1 : w8Cofactor D 13 * 13 ^ D.factorization 13 = D :=
            Nat.div_mul_cancel (Nat.ordProj_dvd D 13)
          have h2 : (29 * 3 ^ D.factorization 3) * 13 ^ D.factorization 13 = D := by
            rw [hexpD 13 (haqD 13 (by decide)), hexpD 3 (haqD 3 (by decide)), hDeq]
            nth_rewrite 3 [hprod']
            ring
          exact Nat.mul_right_cancel (m := 13 ^ D.factorization 13) (pow_pos (by norm_num) _) (by rw [h1, h2])
      have hb3eqD : D.factorization 3 = 1 := by
        have hfD3 : 1 ≤ D.factorization 3 := by
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hf3
        omega
      have hle := hres 13 (by norm_num) hdvdD13
      rw [hcof133, hb3eqD] at hle
      norm_num at hle
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((140 : ℚ) / 87) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 29 then 1 else (if p = 3 then 2 else (if p = 13 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 29
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 29 ({3, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 29 then 1 else (if p = 3 then 2 else (if p = 13 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((140 : ℚ) / 87) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 29 ({3, 13} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({29} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
          · show e.factorization 13 ≤ w20Kappa 7 ({29} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({29} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
          rcases hpS with rfl | rfl | rfl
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
          · show e.factorization 13 ≤ w20Kappa 17 ({29} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (((140 : ℚ) / 87) - w20Fprod (insert 29 ({3, 13} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (((140 : ℚ) / 87) - w20Fprod (insert 29 ({3, 13} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)))) ≤ (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((140 : ℚ) / 87) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0047
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((140 : ℝ) / 87) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((140 : ℚ) / 87) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((140 : ℝ) / 87))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((140 : ℝ) / 87)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((140 : ℝ) / 87)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((140 : ℚ) / 87) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
  · by_cases hb3 : D.factorization 3 ≤ 1
    · exfalso
      have hcof133 : w8Cofactor D 13 = 31 * 3 ^ D.factorization 3 := by
          have h1 : w8Cofactor D 13 * 13 ^ D.factorization 13 = D :=
            Nat.div_mul_cancel (Nat.ordProj_dvd D 13)
          have h2 : (31 * 3 ^ D.factorization 3) * 13 ^ D.factorization 13 = D := by
            rw [hexpD 13 (haqD 13 (by decide)), hexpD 3 (haqD 3 (by decide)), hDeq]
            nth_rewrite 3 [hprod']
            ring
          exact Nat.mul_right_cancel (m := 13 ^ D.factorization 13) (pow_pos (by norm_num) _) (by rw [h1, h2])
      have hb3eqD : D.factorization 3 = 1 := by
        have hfD3 : 1 ≤ D.factorization 3 := by
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hf3
        omega
      have hle := hres 13 (by norm_num) hdvdD13
      rw [hcof133, hb3eqD] at hle
      norm_num at hle
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((448 : ℚ) / 279) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 31 then 1 else (if p = 3 then 2 else (if p = 13 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 31
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 31 ({3, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 31 then 1 else (if p = 3 then 2 else (if p = 13 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((448 : ℚ) / 279) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 31 ({3, 13} : Finset ℕ)) (w20Kappa s ({31} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({31} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
          · show e.factorization 13 ≤ w20Kappa 7 ({31} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({31} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
          rcases hpS with rfl | rfl | rfl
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
          · show e.factorization 13 ≤ w20Kappa 17 ({31} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (((448 : ℚ) / 279) - w20Fprod (insert 31 ({3, 13} : Finset ℕ)) (w20Kappa s ({31} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (((448 : ℚ) / 279) - w20Fprod (insert 31 ({3, 13} : Finset ℕ)) (w20Kappa s ({31} : Finset ℕ)))) ≤ (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((448 : ℚ) / 279) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0048
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((448 : ℝ) / 279) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((448 : ℚ) / 279) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((448 : ℝ) / 279))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((448 : ℝ) / 279)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((448 : ℝ) / 279)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((448 : ℚ) / 279) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
  · by_cases hb3 : D.factorization 3 ≤ 1
    · exfalso
      have hcof133 : w8Cofactor D 13 = 37 * 3 ^ D.factorization 3 := by
          have h1 : w8Cofactor D 13 * 13 ^ D.factorization 13 = D :=
            Nat.div_mul_cancel (Nat.ordProj_dvd D 13)
          have h2 : (37 * 3 ^ D.factorization 3) * 13 ^ D.factorization 13 = D := by
            rw [hexpD 13 (haqD 13 (by decide)), hexpD 3 (haqD 3 (by decide)), hDeq]
            nth_rewrite 3 [hprod']
            ring
          exact Nat.mul_right_cancel (m := 13 ^ D.factorization 13) (pow_pos (by norm_num) _) (by rw [h1, h2])
      have hb3eqD : D.factorization 3 = 1 := by
        have hfD3 : 1 ≤ D.factorization 3 := by
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hf3
        omega
      have hle := hres 13 (by norm_num) hdvdD13
      rw [hcof133, hb3eqD] at hle
      norm_num at hle
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((532 : ℚ) / 333) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 37 then 1 else (if p = 3 then 2 else (if p = 13 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 37
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 37 ({3, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 37 then 1 else (if p = 3 then 2 else (if p = 13 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((532 : ℚ) / 333) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 37 ({3, 13} : Finset ℕ)) (w20Kappa s ({37} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({37} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
          · show e.factorization 13 ≤ w20Kappa 7 ({37} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({37} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
          rcases hpS with rfl | rfl | rfl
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
          · show e.factorization 13 ≤ w20Kappa 17 ({37} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (((532 : ℚ) / 333) - w20Fprod (insert 37 ({3, 13} : Finset ℕ)) (w20Kappa s ({37} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (((532 : ℚ) / 333) - w20Fprod (insert 37 ({3, 13} : Finset ℕ)) (w20Kappa s ({37} : Finset ℕ)))) ≤ (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((532 : ℚ) / 333) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0049
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((532 : ℝ) / 333) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((532 : ℚ) / 333) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((532 : ℝ) / 333))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((532 : ℝ) / 333)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((532 : ℝ) / 333)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((532 : ℚ) / 333) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
  · by_cases hb3 : D.factorization 3 ≤ 1
    · exfalso
      have hcof133 : w8Cofactor D 13 = 41 * 3 ^ D.factorization 3 := by
          have h1 : w8Cofactor D 13 * 13 ^ D.factorization 13 = D :=
            Nat.div_mul_cancel (Nat.ordProj_dvd D 13)
          have h2 : (41 * 3 ^ D.factorization 3) * 13 ^ D.factorization 13 = D := by
            rw [hexpD 13 (haqD 13 (by decide)), hexpD 3 (haqD 3 (by decide)), hDeq]
            nth_rewrite 3 [hprod']
            ring
          exact Nat.mul_right_cancel (m := 13 ^ D.factorization 13) (pow_pos (by norm_num) _) (by rw [h1, h2])
      have hb3eqD : D.factorization 3 = 1 := by
        have hfD3 : 1 ≤ D.factorization 3 := by
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hf3
        omega
      have hle := hres 13 (by norm_num) hdvdD13
      rw [hcof133, hb3eqD] at hle
      norm_num at hle
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((196 : ℚ) / 123) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 41 then 1 else (if p = 3 then 2 else (if p = 13 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 41
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 41 ({3, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 41 then 1 else (if p = 3 then 2 else (if p = 13 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((196 : ℚ) / 123) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 41 ({3, 13} : Finset ℕ)) (w20Kappa s ({41} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({41} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
          · show e.factorization 13 ≤ w20Kappa 7 ({41} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({41} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
          rcases hpS with rfl | rfl | rfl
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
          · show e.factorization 13 ≤ w20Kappa 17 ({41} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (((196 : ℚ) / 123) - w20Fprod (insert 41 ({3, 13} : Finset ℕ)) (w20Kappa s ({41} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (((196 : ℚ) / 123) - w20Fprod (insert 41 ({3, 13} : Finset ℕ)) (w20Kappa s ({41} : Finset ℕ)))) ≤ (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((196 : ℚ) / 123) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0050
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((196 : ℝ) / 123) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((196 : ℚ) / 123) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((196 : ℝ) / 123))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((196 : ℝ) / 123)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((196 : ℝ) / 123)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((196 : ℚ) / 123) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
  · by_cases hb3 : D.factorization 3 ≤ 1
    · exfalso
      have hcof133 : w8Cofactor D 13 = 43 * 3 ^ D.factorization 3 := by
          have h1 : w8Cofactor D 13 * 13 ^ D.factorization 13 = D :=
            Nat.div_mul_cancel (Nat.ordProj_dvd D 13)
          have h2 : (43 * 3 ^ D.factorization 3) * 13 ^ D.factorization 13 = D := by
            rw [hexpD 13 (haqD 13 (by decide)), hexpD 3 (haqD 3 (by decide)), hDeq]
            nth_rewrite 3 [hprod']
            ring
          exact Nat.mul_right_cancel (m := 13 ^ D.factorization 13) (pow_pos (by norm_num) _) (by rw [h1, h2])
      have hb3eqD : D.factorization 3 = 1 := by
        have hfD3 : 1 ≤ D.factorization 3 := by
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hf3
        omega
      have hle := hres 13 (by norm_num) hdvdD13
      rw [hcof133, hb3eqD] at hle
      norm_num at hle
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((616 : ℚ) / 387) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 43 then 1 else (if p = 3 then 2 else (if p = 13 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 43
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 43 ({3, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 43 then 1 else (if p = 3 then 2 else (if p = 13 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((616 : ℚ) / 387) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 43 ({3, 13} : Finset ℕ)) (w20Kappa s ({43} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({43} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
          · show e.factorization 13 ≤ w20Kappa 7 ({43} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({43} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
          rcases hpS with rfl | rfl | rfl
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
          · show e.factorization 13 ≤ w20Kappa 17 ({43} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (((616 : ℚ) / 387) - w20Fprod (insert 43 ({3, 13} : Finset ℕ)) (w20Kappa s ({43} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (((616 : ℚ) / 387) - w20Fprod (insert 43 ({3, 13} : Finset ℕ)) (w20Kappa s ({43} : Finset ℕ)))) ≤ (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((616 : ℚ) / 387) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0051
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((616 : ℝ) / 387) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((616 : ℚ) / 387) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((616 : ℝ) / 387))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((616 : ℝ) / 387)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((616 : ℝ) / 387)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((616 : ℚ) / 387) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
  · by_cases hb3 : D.factorization 3 ≤ 1
    · exfalso
      have hcof133 : w8Cofactor D 13 = 47 * 3 ^ D.factorization 3 := by
          have h1 : w8Cofactor D 13 * 13 ^ D.factorization 13 = D :=
            Nat.div_mul_cancel (Nat.ordProj_dvd D 13)
          have h2 : (47 * 3 ^ D.factorization 3) * 13 ^ D.factorization 13 = D := by
            rw [hexpD 13 (haqD 13 (by decide)), hexpD 3 (haqD 3 (by decide)), hDeq]
            nth_rewrite 3 [hprod']
            ring
          exact Nat.mul_right_cancel (m := 13 ^ D.factorization 13) (pow_pos (by norm_num) _) (by rw [h1, h2])
      have hb3eqD : D.factorization 3 = 1 := by
        have hfD3 : 1 ≤ D.factorization 3 := by
          rw [hexpD 3 (haqD 3 (by decide))]
          exact hf3
        omega
      have hle := hres 13 (by norm_num) hdvdD13
      rw [hcof133, hb3eqD] at hle
      norm_num at hle
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((224 : ℚ) / 141) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 47 then 1 else (if p = 3 then 2 else (if p = 13 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 47
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 47 ({3, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 47 then 1 else (if p = 3 then 2 else (if p = 13 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((224 : ℚ) / 141) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 47 ({3, 13} : Finset ℕ)) (w20Kappa s ({47} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({47} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
          · show e.factorization 13 ≤ w20Kappa 7 ({47} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({47} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
          rcases hpS with rfl | rfl | rfl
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
          · show e.factorization 13 ≤ w20Kappa 17 ({47} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 141) - w20Fprod (insert 47 ({3, 13} : Finset ℕ)) (w20Kappa s ({47} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (((224 : ℚ) / 141) - w20Fprod (insert 47 ({3, 13} : Finset ℕ)) (w20Kappa s ({47} : Finset ℕ)))) ≤ (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((224 : ℚ) / 141) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0052
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((224 : ℝ) / 141) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((224 : ℚ) / 141) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((224 : ℝ) / 141))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((224 : ℝ) / 141)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((224 : ℝ) / 141)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((224 : ℚ) / 141) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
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
      have htD : (((1008 : ℚ) / 689) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 53 then 1 else (if p = 3 then 1 else (if p = 13 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 53
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 53 ({3, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 53 then 1 else (if p = 3 then 1 else (if p = 13 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((1008 : ℚ) / 689) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 53 ({3, 13} : Finset ℕ)) (w20Kappa s ({3, 53} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3, 53} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
          · show e.factorization 13 ≤ w20Kappa 7 ({3, 53} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3, 53} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
          rcases hpS with rfl | rfl | rfl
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
          · show e.factorization 13 ≤ w20Kappa 17 ({3, 53} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (((1008 : ℚ) / 689) - w20Fprod (insert 53 ({3, 13} : Finset ℕ)) (w20Kappa s ({3, 53} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (((1008 : ℚ) / 689) - w20Fprod (insert 53 ({3, 13} : Finset ℕ)) (w20Kappa s ({3, 53} : Finset ℕ)))) ≤ (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1008 : ℚ) / 689) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0053
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((1008 : ℝ) / 689) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((1008 : ℚ) / 689) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1008 : ℝ) / 689))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((1008 : ℝ) / 689)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1008 : ℝ) / 689)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1008 : ℚ) / 689) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((84 : ℚ) / 53) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 53 then 1 else (if p = 3 then 2 else (if p = 13 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 53
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 53 ({3, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 53 then 1 else (if p = 3 then 2 else (if p = 13 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((84 : ℚ) / 53) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 53 ({3, 13} : Finset ℕ)) (w20Kappa s ({53} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({53} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
          · show e.factorization 13 ≤ w20Kappa 7 ({53} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({53} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
          rcases hpS with rfl | rfl | rfl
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
          · show e.factorization 13 ≤ w20Kappa 17 ({53} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (((84 : ℚ) / 53) - w20Fprod (insert 53 ({3, 13} : Finset ℕ)) (w20Kappa s ({53} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (((84 : ℚ) / 53) - w20Fprod (insert 53 ({3, 13} : Finset ℕ)) (w20Kappa s ({53} : Finset ℕ)))) ≤ (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((84 : ℚ) / 53) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0054
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((84 : ℝ) / 53) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((84 : ℚ) / 53) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((84 : ℝ) / 53))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((84 : ℝ) / 53)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((84 : ℝ) / 53)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((84 : ℚ) / 53) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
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
      have htD : (((1120 : ℚ) / 767) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 59 then 1 else (if p = 3 then 1 else (if p = 13 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 59
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 59 ({3, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 59 then 1 else (if p = 3 then 1 else (if p = 13 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((1120 : ℚ) / 767) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 59 ({3, 13} : Finset ℕ)) (w20Kappa s ({3, 59} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3, 59} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
          · show e.factorization 13 ≤ w20Kappa 7 ({3, 59} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3, 59} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
          rcases hpS with rfl | rfl | rfl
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
          · show e.factorization 13 ≤ w20Kappa 17 ({3, 59} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (((1120 : ℚ) / 767) - w20Fprod (insert 59 ({3, 13} : Finset ℕ)) (w20Kappa s ({3, 59} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (((1120 : ℚ) / 767) - w20Fprod (insert 59 ({3, 13} : Finset ℕ)) (w20Kappa s ({3, 59} : Finset ℕ)))) ≤ (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1120 : ℚ) / 767) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0055
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((1120 : ℝ) / 767) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((1120 : ℚ) / 767) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1120 : ℝ) / 767))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((1120 : ℝ) / 767)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1120 : ℝ) / 767)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1120 : ℚ) / 767) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((280 : ℚ) / 177) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 59 then 1 else (if p = 3 then 2 else (if p = 13 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 59
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 59 ({3, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 59 then 1 else (if p = 3 then 2 else (if p = 13 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((280 : ℚ) / 177) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 59 ({3, 13} : Finset ℕ)) (w20Kappa s ({59} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({59} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
          · show e.factorization 13 ≤ w20Kappa 7 ({59} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({59} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
          rcases hpS with rfl | rfl | rfl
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
          · show e.factorization 13 ≤ w20Kappa 17 ({59} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (((280 : ℚ) / 177) - w20Fprod (insert 59 ({3, 13} : Finset ℕ)) (w20Kappa s ({59} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (((280 : ℚ) / 177) - w20Fprod (insert 59 ({3, 13} : Finset ℕ)) (w20Kappa s ({59} : Finset ℕ)))) ≤ (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((280 : ℚ) / 177) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0056
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((280 : ℝ) / 177) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((280 : ℚ) / 177) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((280 : ℝ) / 177))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((280 : ℝ) / 177)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((280 : ℝ) / 177)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((280 : ℚ) / 177) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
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
      have htD : (((3472 : ℚ) / 2379) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 61 then 1 else (if p = 3 then 1 else (if p = 13 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 61
            exact le_of_eq hbq.symm
          · show (1 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hf3
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 61 ({3, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 61 then 1 else (if p = 3 then 1 else (if p = 13 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((3472 : ℚ) / 2379) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 61 ({3, 13} : Finset ℕ)) (w20Kappa s ({3, 61} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({3, 61} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
          · show e.factorization 13 ≤ w20Kappa 7 ({3, 61} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3, 61} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
          rcases hpS with rfl | rfl | rfl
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
          · show e.factorization 13 ≤ w20Kappa 17 ({3, 61} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (((3472 : ℚ) / 2379) - w20Fprod (insert 61 ({3, 13} : Finset ℕ)) (w20Kappa s ({3, 61} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (((3472 : ℚ) / 2379) - w20Fprod (insert 61 ({3, 13} : Finset ℕ)) (w20Kappa s ({3, 61} : Finset ℕ)))) ≤ (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((3472 : ℚ) / 2379) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0057
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((3472 : ℝ) / 2379) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((3472 : ℚ) / 2379) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((3472 : ℝ) / 2379))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((3472 : ℝ) / 2379)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((3472 : ℝ) / 2379)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((3472 : ℚ) / 2379) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hfL3 : 2 ≤ D'.factorization 3 := by
        have h2 := hexpD 3 (haqD 3 (by decide))
        omega
      have htD : (((868 : ℚ) / 549) : ℚ) ≤ I D := by
        have hprod := w20_prod_f_le_I hDne (L := (fun p => if p = 61 then 1 else (if p = 3 then 2 else (if p = 13 then 1 else 1)))) (by
          intro p hp
          rw [hsuppD] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · show (1 : ℕ) ≤ D.factorization 61
            exact le_of_eq hbq.symm
          · show (2 : ℕ) ≤ D.factorization 3
            rw [hexpD 3 (haqD 3 (by decide))]
            exact hfL3
          · show (1 : ℕ) ≤ D.factorization 13
            rw [hexpD 13 (haqD 13 (by decide))]
            exact hf13)
        rw [hsuppD] at hprod
        have heval : (∏ p ∈ insert 61 ({3, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => if p = 61 then 1 else (if p = 3 then 2 else (if p = 13 then 1 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
            ((868 : ℚ) / 549) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hBle1 : ∀ s ∈ ({7, 11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod (insert 61 ({3, 13} : Finset ℕ)) (w20Kappa s ({61} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := ({61} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
          · show e.factorization 13 ≤ w20Kappa 7 ({61} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({61} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hsuppD] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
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
          rcases hpS with rfl | rfl | rfl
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
          · show e.factorization 13 ≤ w20Kappa 17 ({61} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hsuppD] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (((868 : ℚ) / 549) - w20Fprod (insert 61 ({3, 13} : Finset ℕ)) (w20Kappa s ({61} : Finset ℕ)))) ≤
          ∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, htD]
      have hD1 : (D : ℚ) * (∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (((868 : ℚ) / 549) - w20Fprod (insert 61 ({3, 13} : Finset ℕ)) (w20Kappa s ({61} : Finset ℕ)))) ≤ (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({7, 11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((7 * 11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfamQD]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((868 : ℚ) / 549) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Aqd_0058
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        linarith [hmul, hD1]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((868 : ℝ) / 549) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((868 : ℚ) / 549) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr htD
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((868 : ℝ) / 549))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((868 : ℝ) / 549)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((868 : ℝ) / 549)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((868 : ℚ) / 549) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]

end Erdos470
