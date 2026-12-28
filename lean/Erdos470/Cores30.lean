import Erdos470.Cores21
import Mathlib.Tactic

namespace Erdos470



open Finset

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_0_b1 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({3, 11, 17, 19, 23} : Finset ℕ)) (hb3 : D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hqD' : ¬ q ∣ D' := fun h => hqM (dvd_trans h hD'dvdMc)
  have hvq1 : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
    intro s hs
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 11, 17, 19, 23} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqPV : q ∉ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsB] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hcofDq : w8Cofactor D q = D' := by
    unfold w8Cofactor
    rw [hvq1, pow_one, hDeq]
    exact Nat.mul_div_cancel_left D' hq.pos
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 5
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((165888 : ℚ) / 81719) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({3, 11, 17, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((165888 : ℚ) / 81719) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    exfalso
    have hIlt : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 (by omega)
    linarith [ht, hIlt]
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 7
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((1105920 : ℚ) / 572033) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 7 ({3, 11, 17, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((1105920 : ℚ) / 572033) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 1716099 ≤ D := by
      have hprodle : (∏ p ∈ (insert 7 ({3, 11, 17, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 7 ({3, 11, 17, 19, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 7 ({3, 11, 17, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 1716099 := by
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
      have h12q : 12 * 7 * 7 ≤ D := by
        have hresq : 12 * 7 ≤ D' := by
          have h1 := hres 7 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 7 * 7 = 7 * (12 * 7) := by ring
          _ ≤ 7 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({3, 7} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
      · omega
    have hD'ltMc : D' < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := by
      have h1 : 7 * D' < 7 * (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) := by
        rw [← hDeq, Nat.mul_comm 7 (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e)]
        exact hDlt
      exact (Nat.mul_lt_mul_left (by norm_num)).mp h1
    obtain ⟨p, hpPV, hplt⟩ := w19_exists_lt_of_lt hD'dvdMc (by positivity) hD'0 (w19_supp_tupleB ha3 hb1 hc1 hd1 he1) hSeq hD'ltMc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
    rcases hpPV with rfl | rfl | rfl | rfl | rfl
    · -- p* = 3
      have hltps : D.factorization 3 < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7).factorization 3 := by
        have hqf : (7).factorization 3 = 0 := by
          rw [(by norm_num : Nat.Prime 7).factorization, Finsupp.single_apply, if_neg (by norm_num : ¬ (7 : ℕ) = 3)]
        have e2 : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7).factorization 3 = (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization 3 := by
          rw [Nat.factorization_mul (by positivity) (by norm_num), Finsupp.add_apply, hqf, add_zero]
        rw [hexpD 3 (haqD 3 (by decide)), e2]
        exact hplt
      have hexc := w19_excess_at_of_lt (p := 3) (by norm_num) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hltps
      have hsuppE : (w8Cofactor D 3).primeFactors = ({11, 17, 19, 23, 7} : Finset ℕ) := by
        rw [w20_supp_cofactor (by norm_num) (by omega), hsuppD0]
        decide
      have htE : ((829440 : ℚ) / 572033) ≤ I (w8Cofactor D 3) := by
        have hLvE : ∀ p ∈ (w8Cofactor D 3).primeFactors, (fun p => if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ (w8Cofactor D 3).factorization p := by
          intro p hp
          rw [hsuppE] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show 1 ≤ (w8Cofactor D 3).factorization 11
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (11 : ℕ) ≠ 3)]
            exact hLv 11 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 3).factorization 17
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (17 : ℕ) ≠ 3)]
            exact hLv 17 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 3).factorization 19
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (19 : ℕ) ≠ 3)]
            exact hLv 19 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 3).factorization 23
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (23 : ℕ) ≠ 3)]
            exact hLv 23 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 3).factorization 7
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (7 : ℕ) ≠ 3)]
            exact hLv 7 (by rw [hsuppD0]; decide)
        have hprod := w20_prod_f_le_I (D := w8Cofactor D 3) (w19_cofactor_ne (by norm_num) (by omega)) (L := fun p => if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLvE
        rw [hsuppE] at hprod
        have heval : (∏ p ∈ ({11, 17, 19, 23, 7} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((829440 : ℚ) / 572033) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hCEfacts : ∀ p ∈ ({7} : Finset ℕ), (w8Cofactor D 3).factorization p ≤ 1 := by
        intro p hp
        fin_cases hp
        · rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (7 : ℕ) ≠ 3)]
          omega
      have hFE : w20Fprod ({11, 17, 19, 23, 7} : Finset ℕ) (w20Kappa 3 ({7} : Finset ℕ)) = (1 : ℚ) := by
        norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
      have hXE : w20Cross2 ({11, 17, 19, 23, 7} : Finset ℕ) 3 = (0 : ℚ) := by
        unfold w20Cross2
        rw [show ((({11, 17, 19, 23, 7} : Finset ℕ)) ×ˢ (({11, 17, 19, 23, 7} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
        norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
      have hBE : w20Fprod (w8Cofactor D 3).primeFactors (w20Kappa 3 ({7} : Finset ℕ)) - w20Cross2 (w8Cofactor D 3).primeFactors 3 ≤ (1 : ℚ) := by
        rw [hsuppE, hFE, hXE]; norm_num
      have hsumE := w19_sum_ge_of_threshold (D := w8Cofactor D 3) (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) (by norm_num) htE (w19_kappa_hyp_gen (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) hCEfacts) hBE
      have hcertE : (2 - ((1105920 : ℚ) / 572033)) + (51 : ℚ) / (1716099 : ℚ) ≤ 3 * (((829440 : ℚ) / 572033) - (1 : ℚ)) := by norm_num
      have hPsiN := w19_excess_bmid hexc ht hsumE hcertE (by norm_num) hDminN (by omega)
      exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
    · -- p* = 11
      have hltps : D.factorization 11 < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7).factorization 11 := by
        have hqf : (7).factorization 11 = 0 := by
          rw [(by norm_num : Nat.Prime 7).factorization, Finsupp.single_apply, if_neg (by norm_num : ¬ (7 : ℕ) = 11)]
        have e2 : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7).factorization 11 = (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization 11 := by
          rw [Nat.factorization_mul (by positivity) (by norm_num), Finsupp.add_apply, hqf, add_zero]
        rw [hexpD 11 (haqD 11 (by decide)), e2]
        exact hplt
      have hexc := w19_excess_at_of_lt (p := 11) (by norm_num) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hltps
      have hsuppE : (w8Cofactor D 11).primeFactors = ({3, 17, 19, 23, 7} : Finset ℕ) := by
        rw [w20_supp_cofactor (by norm_num) (by omega), hsuppD0]
        decide
      have htE : ((92160 : ℚ) / 52003) ≤ I (w8Cofactor D 11) := by
        have hLvE : ∀ p ∈ (w8Cofactor D 11).primeFactors, (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ (w8Cofactor D 11).factorization p := by
          intro p hp
          rw [hsuppE] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show 1 ≤ (w8Cofactor D 11).factorization 3
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (3 : ℕ) ≠ 11)]
            exact hLv 3 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 11).factorization 17
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (17 : ℕ) ≠ 11)]
            exact hLv 17 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 11).factorization 19
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (19 : ℕ) ≠ 11)]
            exact hLv 19 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 11).factorization 23
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (23 : ℕ) ≠ 11)]
            exact hLv 23 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 11).factorization 7
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (7 : ℕ) ≠ 11)]
            exact hLv 7 (by rw [hsuppD0]; decide)
        have hprod := w20_prod_f_le_I (D := w8Cofactor D 11) (w19_cofactor_ne (by norm_num) (by omega)) (L := fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLvE
        rw [hsuppE] at hprod
        have heval : (∏ p ∈ ({3, 17, 19, 23, 7} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((92160 : ℚ) / 52003) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hCEfacts : ∀ p ∈ ({3, 7} : Finset ℕ), (w8Cofactor D 11).factorization p ≤ 1 := by
        intro p hp
        fin_cases hp
        · rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (3 : ℕ) ≠ 11)]
          exact hb3
        · rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (7 : ℕ) ≠ 11)]
          omega
      have hFE : w20Fprod ({3, 17, 19, 23, 7} : Finset ℕ) (w20Kappa 11 ({3, 7} : Finset ℕ)) = ((32 : ℚ) / 21) := by
        norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
      have hXE : w20Cross2 ({3, 17, 19, 23, 7} : Finset ℕ) 11 = ((1 : ℚ) / 21) := by
        unfold w20Cross2
        rw [show ((({3, 17, 19, 23, 7} : Finset ℕ)) ×ˢ (({3, 17, 19, 23, 7} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = {(3, 7)} from by decide]
        norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
      have hBE : w20Fprod (w8Cofactor D 11).primeFactors (w20Kappa 11 ({3, 7} : Finset ℕ)) - w20Cross2 (w8Cofactor D 11).primeFactors 11 ≤ ((31 : ℚ) / 21) := by
        rw [hsuppE, hFE, hXE]; norm_num
      have hsumE := w19_sum_ge_of_threshold (D := w8Cofactor D 11) (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) (by norm_num) htE (w19_kappa_hyp_gen (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) hCEfacts) hBE
      have hcertE : (2 - ((1105920 : ℚ) / 572033)) + (51 : ℚ) / (1716099 : ℚ) ≤ 11 * (((92160 : ℚ) / 52003) - ((31 : ℚ) / 21)) := by norm_num
      have hPsiN := w19_excess_bmid hexc ht hsumE hcertE (by norm_num) hDminN (by omega)
      exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
    · -- p* = 17
      have hltps : D.factorization 17 < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7).factorization 17 := by
        have hqf : (7).factorization 17 = 0 := by
          rw [(by norm_num : Nat.Prime 7).factorization, Finsupp.single_apply, if_neg (by norm_num : ¬ (7 : ℕ) = 17)]
        have e2 : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7).factorization 17 = (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization 17 := by
          rw [Nat.factorization_mul (by positivity) (by norm_num), Finsupp.add_apply, hqf, add_zero]
        rw [hexpD 17 (haqD 17 (by decide)), e2]
        exact hplt
      have hexc := w19_excess_at_of_lt (p := 17) (by norm_num) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hltps
      have hsuppE : (w8Cofactor D 17).primeFactors = ({3, 11, 19, 23, 7} : Finset ℕ) := by
        rw [w20_supp_cofactor (by norm_num) (by omega), hsuppD0]
        decide
      have htE : ((61440 : ℚ) / 33649) ≤ I (w8Cofactor D 17) := by
        have hLvE : ∀ p ∈ (w8Cofactor D 17).primeFactors, (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ (w8Cofactor D 17).factorization p := by
          intro p hp
          rw [hsuppE] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show 1 ≤ (w8Cofactor D 17).factorization 3
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (3 : ℕ) ≠ 17)]
            exact hLv 3 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 17).factorization 11
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (11 : ℕ) ≠ 17)]
            exact hLv 11 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 17).factorization 19
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (19 : ℕ) ≠ 17)]
            exact hLv 19 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 17).factorization 23
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (23 : ℕ) ≠ 17)]
            exact hLv 23 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 17).factorization 7
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (7 : ℕ) ≠ 17)]
            exact hLv 7 (by rw [hsuppD0]; decide)
        have hprod := w20_prod_f_le_I (D := w8Cofactor D 17) (w19_cofactor_ne (by norm_num) (by omega)) (L := fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLvE
        rw [hsuppE] at hprod
        have heval : (∏ p ∈ ({3, 11, 19, 23, 7} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((61440 : ℚ) / 33649) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hCEfacts : ∀ p ∈ ({3, 7} : Finset ℕ), (w8Cofactor D 17).factorization p ≤ 1 := by
        intro p hp
        fin_cases hp
        · rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (3 : ℕ) ≠ 17)]
          exact hb3
        · rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (7 : ℕ) ≠ 17)]
          omega
      have hFE : w20Fprod ({3, 11, 19, 23, 7} : Finset ℕ) (w20Kappa 17 ({3, 7} : Finset ℕ)) = ((128 : ℚ) / 77) := by
        norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
      have hXE : w20Cross2 ({3, 11, 19, 23, 7} : Finset ℕ) 17 = ((1 : ℚ) / 11) := by
        unfold w20Cross2
        rw [show ((({3, 11, 19, 23, 7} : Finset ℕ)) ×ˢ (({3, 11, 19, 23, 7} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11), (3, 7), (7, 11)} from by decide]
        norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
      have hBE : w20Fprod (w8Cofactor D 17).primeFactors (w20Kappa 17 ({3, 7} : Finset ℕ)) - w20Cross2 (w8Cofactor D 17).primeFactors 17 ≤ ((11 : ℚ) / 7) := by
        rw [hsuppE, hFE, hXE]; norm_num
      have hsumE := w19_sum_ge_of_threshold (D := w8Cofactor D 17) (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) (by norm_num) htE (w19_kappa_hyp_gen (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) hCEfacts) hBE
      have hcertE : (2 - ((1105920 : ℚ) / 572033)) + (51 : ℚ) / (1716099 : ℚ) ≤ 17 * (((61440 : ℚ) / 33649) - ((11 : ℚ) / 7)) := by norm_num
      have hPsiN := w19_excess_bmid hexc ht hsumE hcertE (by norm_num) hDminN (by omega)
      exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
    · -- p* = 19
      have hltps : D.factorization 19 < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7).factorization 19 := by
        have hqf : (7).factorization 19 = 0 := by
          rw [(by norm_num : Nat.Prime 7).factorization, Finsupp.single_apply, if_neg (by norm_num : ¬ (7 : ℕ) = 19)]
        have e2 : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7).factorization 19 = (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization 19 := by
          rw [Nat.factorization_mul (by positivity) (by norm_num), Finsupp.add_apply, hqf, add_zero]
        rw [hexpD 19 (haqD 19 (by decide)), e2]
        exact hplt
      have hexc := w19_excess_at_of_lt (p := 19) (by norm_num) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hltps
      have hsuppE : (w8Cofactor D 19).primeFactors = ({3, 11, 17, 23, 7} : Finset ℕ) := by
        rw [w20_supp_cofactor (by norm_num) (by omega), hsuppD0]
        decide
      have htE : ((55296 : ℚ) / 30107) ≤ I (w8Cofactor D 19) := by
        have hLvE : ∀ p ∈ (w8Cofactor D 19).primeFactors, (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p ≤ (w8Cofactor D 19).factorization p := by
          intro p hp
          rw [hsuppE] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show 1 ≤ (w8Cofactor D 19).factorization 3
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (3 : ℕ) ≠ 19)]
            exact hLv 3 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 19).factorization 11
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (11 : ℕ) ≠ 19)]
            exact hLv 11 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 19).factorization 17
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (17 : ℕ) ≠ 19)]
            exact hLv 17 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 19).factorization 23
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (23 : ℕ) ≠ 19)]
            exact hLv 23 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 19).factorization 7
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (7 : ℕ) ≠ 19)]
            exact hLv 7 (by rw [hsuppD0]; decide)
        have hprod := w20_prod_f_le_I (D := w8Cofactor D 19) (w19_cofactor_ne (by norm_num) (by omega)) (L := fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) hLvE
        rw [hsuppE] at hprod
        have heval : (∏ p ∈ ({3, 11, 17, 23, 7} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((55296 : ℚ) / 30107) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hCEfacts : ∀ p ∈ ({3, 7} : Finset ℕ), (w8Cofactor D 19).factorization p ≤ 1 := by
        intro p hp
        fin_cases hp
        · rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (3 : ℕ) ≠ 19)]
          exact hb3
        · rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (7 : ℕ) ≠ 19)]
          omega
      have hFE : w20Fprod ({3, 11, 17, 23, 7} : Finset ℕ) (w20Kappa 19 ({3, 7} : Finset ℕ)) = ((2304 : ℚ) / 1309) := by
        norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
      have hXE : w20Cross2 ({3, 11, 17, 23, 7} : Finset ℕ) 19 = ((488 : ℚ) / 3927) := by
        unfold w20Cross2
        rw [show ((({3, 11, 17, 23, 7} : Finset ℕ)) ×ˢ (({3, 11, 17, 23, 7} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 17), (3, 7), (11, 17), (7, 11), (7, 17)} from by decide]
        norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
      have hBE : w20Fprod (w8Cofactor D 19).primeFactors (w20Kappa 19 ({3, 7} : Finset ℕ)) - w20Cross2 (w8Cofactor D 19).primeFactors 19 ≤ ((584 : ℚ) / 357) := by
        rw [hsuppE, hFE, hXE]; norm_num
      have hsumE := w19_sum_ge_of_threshold (D := w8Cofactor D 19) (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) (by norm_num) htE (w19_kappa_hyp_gen (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) hCEfacts) hBE
      have hcertE : (2 - ((1105920 : ℚ) / 572033)) + (51 : ℚ) / (1716099 : ℚ) ≤ 19 * (((55296 : ℚ) / 30107) - ((584 : ℚ) / 357)) := by norm_num
      have hPsiN := w19_excess_bmid hexc ht hsumE hcertE (by norm_num) hDminN (by omega)
      exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
    · -- p* = 23
      have hltps : D.factorization 23 < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7).factorization 23 := by
        have hqf : (7).factorization 23 = 0 := by
          rw [(by norm_num : Nat.Prime 7).factorization, Finsupp.single_apply, if_neg (by norm_num : ¬ (7 : ℕ) = 23)]
        have e2 : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7).factorization 23 = (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization 23 := by
          rw [Nat.factorization_mul (by positivity) (by norm_num), Finsupp.add_apply, hqf, add_zero]
        rw [hexpD 23 (haqD 23 (by decide)), e2]
        exact hplt
      have hexc := w19_excess_at_of_lt (p := 23) (by norm_num) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hltps
      have hsuppE : (w8Cofactor D 23).primeFactors = ({3, 11, 17, 19, 7} : Finset ℕ) := by
        rw [w20_supp_cofactor (by norm_num) (by omega), hsuppD0]
        decide
      have htE : ((46080 : ℚ) / 24871) ≤ I (w8Cofactor D 23) := by
        have hLvE : ∀ p ∈ (w8Cofactor D 23).primeFactors, (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p ≤ (w8Cofactor D 23).factorization p := by
          intro p hp
          rw [hsuppE] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show 1 ≤ (w8Cofactor D 23).factorization 3
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (3 : ℕ) ≠ 23)]
            exact hLv 3 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 23).factorization 11
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (11 : ℕ) ≠ 23)]
            exact hLv 11 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 23).factorization 17
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (17 : ℕ) ≠ 23)]
            exact hLv 17 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 23).factorization 19
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (19 : ℕ) ≠ 23)]
            exact hLv 19 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 23).factorization 7
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (7 : ℕ) ≠ 23)]
            exact hLv 7 (by rw [hsuppD0]; decide)
        have hprod := w20_prod_f_le_I (D := w8Cofactor D 23) (w19_cofactor_ne (by norm_num) (by omega)) (L := fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) hLvE
        rw [hsuppE] at hprod
        have heval : (∏ p ∈ ({3, 11, 17, 19, 7} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((46080 : ℚ) / 24871) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hCEfacts : ∀ p ∈ ({3, 7} : Finset ℕ), (w8Cofactor D 23).factorization p ≤ 1 := by
        intro p hp
        fin_cases hp
        · rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (3 : ℕ) ≠ 23)]
          exact hb3
        · rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (7 : ℕ) ≠ 23)]
          omega
      have hFE : w20Fprod ({3, 11, 17, 19, 7} : Finset ℕ) (w20Kappa 23 ({3, 7} : Finset ℕ)) = ((46080 : ℚ) / 24871) := by
        norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
      have hXE : w20Cross2 ({3, 11, 17, 19, 7} : Finset ℕ) 23 = ((481 : ℚ) / 4389) := by
        unfold w20Cross2
        rw [show ((({3, 11, 17, 19, 7} : Finset ℕ)) ×ˢ (({3, 11, 17, 19, 7} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 17), (3, 19), (11, 17), (11, 19), (17, 19), (7, 11), (7, 17), (7, 19)} from by decide]
        norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
      have hBE : w20Fprod (w8Cofactor D 23).primeFactors (w20Kappa 23 ({3, 7} : Finset ℕ)) - w20Cross2 (w8Cofactor D 23).primeFactors 23 ≤ ((130063 : ℚ) / 74613) := by
        rw [hsuppE, hFE, hXE]; norm_num
      have hsumE := w19_sum_ge_of_threshold (D := w8Cofactor D 23) (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) (by norm_num) htE (w19_kappa_hyp_gen (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) hCEfacts) hBE
      have hcertE : (2 - ((1105920 : ℚ) / 572033)) + (51 : ℚ) / (1716099 : ℚ) ≤ 23 * (((46080 : ℚ) / 24871) - ((130063 : ℚ) / 74613)) := by norm_num
      have hPsiN := w19_excess_bmid hexc ht hsumE hcertE (by norm_num) hDminN (by omega)
      exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 13
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((1935360 : ℚ) / 1062347) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 13 ({3, 11, 17, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((1935360 : ℚ) / 1062347) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 3187041 ≤ D := by
      have hprodle : (∏ p ∈ (insert 13 ({3, 11, 17, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 13 ({3, 11, 17, 19, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 13 ({3, 11, 17, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 3187041 := by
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
      have h12q : 12 * 13 * 13 ≤ D := by
        have hresq : 12 * 13 ≤ D' := by
          have h1 := hres 13 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 13 * 13 = 13 * (12 * 13) := by ring
          _ ≤ 13 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({3, 13} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
      · omega
    have hD'ltMc : D' < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := by
      have h1 : 13 * D' < 13 * (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) := by
        rw [← hDeq, Nat.mul_comm 13 (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e)]
        exact hDlt
      exact (Nat.mul_lt_mul_left (by norm_num)).mp h1
    obtain ⟨p, hpPV, hplt⟩ := w19_exists_lt_of_lt hD'dvdMc (by positivity) hD'0 (w19_supp_tupleB ha3 hb1 hc1 hd1 he1) hSeq hD'ltMc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
    rcases hpPV with rfl | rfl | rfl | rfl | rfl
    · -- p* = 3
      have hltps : D.factorization 3 < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13).factorization 3 := by
        have hqf : (13).factorization 3 = 0 := by
          rw [(by norm_num : Nat.Prime 13).factorization, Finsupp.single_apply, if_neg (by norm_num : ¬ (13 : ℕ) = 3)]
        have e2 : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13).factorization 3 = (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization 3 := by
          rw [Nat.factorization_mul (by positivity) (by norm_num), Finsupp.add_apply, hqf, add_zero]
        rw [hexpD 3 (haqD 3 (by decide)), e2]
        exact hplt
      have hexc := w19_excess_at_of_lt (p := 3) (by norm_num) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hltps
      have hsuppE : (w8Cofactor D 3).primeFactors = ({11, 17, 19, 23, 13} : Finset ℕ) := by
        rw [w20_supp_cofactor (by norm_num) (by omega), hsuppD0]
        decide
      have htE : ((1451520 : ℚ) / 1062347) ≤ I (w8Cofactor D 3) := by
        have hLvE : ∀ p ∈ (w8Cofactor D 3).primeFactors, (fun p => if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ (w8Cofactor D 3).factorization p := by
          intro p hp
          rw [hsuppE] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show 1 ≤ (w8Cofactor D 3).factorization 11
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (11 : ℕ) ≠ 3)]
            exact hLv 11 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 3).factorization 17
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (17 : ℕ) ≠ 3)]
            exact hLv 17 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 3).factorization 19
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (19 : ℕ) ≠ 3)]
            exact hLv 19 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 3).factorization 23
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (23 : ℕ) ≠ 3)]
            exact hLv 23 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 3).factorization 13
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (13 : ℕ) ≠ 3)]
            exact hLv 13 (by rw [hsuppD0]; decide)
        have hprod := w20_prod_f_le_I (D := w8Cofactor D 3) (w19_cofactor_ne (by norm_num) (by omega)) (L := fun p => if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLvE
        rw [hsuppE] at hprod
        have heval : (∏ p ∈ ({11, 17, 19, 23, 13} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((1451520 : ℚ) / 1062347) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hCEfacts : ∀ p ∈ ({13} : Finset ℕ), (w8Cofactor D 3).factorization p ≤ 1 := by
        intro p hp
        fin_cases hp
        · rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (13 : ℕ) ≠ 3)]
          omega
      have hFE : w20Fprod ({11, 17, 19, 23, 13} : Finset ℕ) (w20Kappa 3 ({13} : Finset ℕ)) = (1 : ℚ) := by
        norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
      have hXE : w20Cross2 ({11, 17, 19, 23, 13} : Finset ℕ) 3 = (0 : ℚ) := by
        unfold w20Cross2
        rw [show ((({11, 17, 19, 23, 13} : Finset ℕ)) ×ˢ (({11, 17, 19, 23, 13} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
        norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
      have hBE : w20Fprod (w8Cofactor D 3).primeFactors (w20Kappa 3 ({13} : Finset ℕ)) - w20Cross2 (w8Cofactor D 3).primeFactors 3 ≤ (1 : ℚ) := by
        rw [hsuppE, hFE, hXE]; norm_num
      have hsumE := w19_sum_ge_of_threshold (D := w8Cofactor D 3) (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) (by norm_num) htE (w19_kappa_hyp_gen (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) hCEfacts) hBE
      have hcertE : (2 - ((1935360 : ℚ) / 1062347)) + (51 : ℚ) / (3187041 : ℚ) ≤ 3 * (((1451520 : ℚ) / 1062347) - (1 : ℚ)) := by norm_num
      have hPsiN := w19_excess_bmid hexc ht hsumE hcertE (by norm_num) hDminN (by omega)
      exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
    · -- p* = 11
      have hltps : D.factorization 11 < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13).factorization 11 := by
        have hqf : (13).factorization 11 = 0 := by
          rw [(by norm_num : Nat.Prime 13).factorization, Finsupp.single_apply, if_neg (by norm_num : ¬ (13 : ℕ) = 11)]
        have e2 : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13).factorization 11 = (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization 11 := by
          rw [Nat.factorization_mul (by positivity) (by norm_num), Finsupp.add_apply, hqf, add_zero]
        rw [hexpD 11 (haqD 11 (by decide)), e2]
        exact hplt
      have hexc := w19_excess_at_of_lt (p := 11) (by norm_num) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hltps
      have hsuppE : (w8Cofactor D 11).primeFactors = ({3, 17, 19, 23, 13} : Finset ℕ) := by
        rw [w20_supp_cofactor (by norm_num) (by omega), hsuppD0]
        decide
      have htE : ((161280 : ℚ) / 96577) ≤ I (w8Cofactor D 11) := by
        have hLvE : ∀ p ∈ (w8Cofactor D 11).primeFactors, (fun p => if p = 3 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ (w8Cofactor D 11).factorization p := by
          intro p hp
          rw [hsuppE] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show 1 ≤ (w8Cofactor D 11).factorization 3
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (3 : ℕ) ≠ 11)]
            exact hLv 3 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 11).factorization 17
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (17 : ℕ) ≠ 11)]
            exact hLv 17 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 11).factorization 19
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (19 : ℕ) ≠ 11)]
            exact hLv 19 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 11).factorization 23
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (23 : ℕ) ≠ 11)]
            exact hLv 23 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 11).factorization 13
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (13 : ℕ) ≠ 11)]
            exact hLv 13 (by rw [hsuppD0]; decide)
        have hprod := w20_prod_f_le_I (D := w8Cofactor D 11) (w19_cofactor_ne (by norm_num) (by omega)) (L := fun p => if p = 3 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLvE
        rw [hsuppE] at hprod
        have heval : (∏ p ∈ ({3, 17, 19, 23, 13} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((161280 : ℚ) / 96577) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hCEfacts : ∀ p ∈ ({3, 13} : Finset ℕ), (w8Cofactor D 11).factorization p ≤ 1 := by
        intro p hp
        fin_cases hp
        · rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (3 : ℕ) ≠ 11)]
          exact hb3
        · rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (13 : ℕ) ≠ 11)]
          omega
      have hFE : w20Fprod ({3, 17, 19, 23, 13} : Finset ℕ) (w20Kappa 11 ({3, 13} : Finset ℕ)) = ((4 : ℚ) / 3) := by
        norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
      have hXE : w20Cross2 ({3, 17, 19, 23, 13} : Finset ℕ) 11 = (0 : ℚ) := by
        unfold w20Cross2
        rw [show ((({3, 17, 19, 23, 13} : Finset ℕ)) ×ˢ (({3, 17, 19, 23, 13} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
        norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
      have hBE : w20Fprod (w8Cofactor D 11).primeFactors (w20Kappa 11 ({3, 13} : Finset ℕ)) - w20Cross2 (w8Cofactor D 11).primeFactors 11 ≤ ((4 : ℚ) / 3) := by
        rw [hsuppE, hFE, hXE]; norm_num
      have hsumE := w19_sum_ge_of_threshold (D := w8Cofactor D 11) (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) (by norm_num) htE (w19_kappa_hyp_gen (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) hCEfacts) hBE
      have hcertE : (2 - ((1935360 : ℚ) / 1062347)) + (51 : ℚ) / (3187041 : ℚ) ≤ 11 * (((161280 : ℚ) / 96577) - ((4 : ℚ) / 3)) := by norm_num
      have hPsiN := w19_excess_bmid hexc ht hsumE hcertE (by norm_num) hDminN (by omega)
      exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
    · -- p* = 17
      have hltps : D.factorization 17 < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13).factorization 17 := by
        have hqf : (13).factorization 17 = 0 := by
          rw [(by norm_num : Nat.Prime 13).factorization, Finsupp.single_apply, if_neg (by norm_num : ¬ (13 : ℕ) = 17)]
        have e2 : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13).factorization 17 = (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization 17 := by
          rw [Nat.factorization_mul (by positivity) (by norm_num), Finsupp.add_apply, hqf, add_zero]
        rw [hexpD 17 (haqD 17 (by decide)), e2]
        exact hplt
      have hexc := w19_excess_at_of_lt (p := 17) (by norm_num) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hltps
      have hsuppE : (w8Cofactor D 17).primeFactors = ({3, 11, 19, 23, 13} : Finset ℕ) := by
        rw [w20_supp_cofactor (by norm_num) (by omega), hsuppD0]
        decide
      have htE : ((107520 : ℚ) / 62491) ≤ I (w8Cofactor D 17) := by
        have hLvE : ∀ p ∈ (w8Cofactor D 17).primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ (w8Cofactor D 17).factorization p := by
          intro p hp
          rw [hsuppE] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show 1 ≤ (w8Cofactor D 17).factorization 3
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (3 : ℕ) ≠ 17)]
            exact hLv 3 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 17).factorization 11
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (11 : ℕ) ≠ 17)]
            exact hLv 11 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 17).factorization 19
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (19 : ℕ) ≠ 17)]
            exact hLv 19 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 17).factorization 23
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (23 : ℕ) ≠ 17)]
            exact hLv 23 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 17).factorization 13
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (13 : ℕ) ≠ 17)]
            exact hLv 13 (by rw [hsuppD0]; decide)
        have hprod := w20_prod_f_le_I (D := w8Cofactor D 17) (w19_cofactor_ne (by norm_num) (by omega)) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLvE
        rw [hsuppE] at hprod
        have heval : (∏ p ∈ ({3, 11, 19, 23, 13} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((107520 : ℚ) / 62491) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hCEfacts : ∀ p ∈ ({3, 13} : Finset ℕ), (w8Cofactor D 17).factorization p ≤ 1 := by
        intro p hp
        fin_cases hp
        · rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (3 : ℕ) ≠ 17)]
          exact hb3
        · rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (13 : ℕ) ≠ 17)]
          omega
      have hFE : w20Fprod ({3, 11, 19, 23, 13} : Finset ℕ) (w20Kappa 17 ({3, 13} : Finset ℕ)) = ((224 : ℚ) / 143) := by
        norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
      have hXE : w20Cross2 ({3, 11, 19, 23, 13} : Finset ℕ) 17 = ((9 : ℚ) / 143) := by
        unfold w20Cross2
        rw [show ((({3, 11, 19, 23, 13} : Finset ℕ)) ×ˢ (({3, 11, 19, 23, 13} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11), (3, 13), (11, 13)} from by decide]
        norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
      have hBE : w20Fprod (w8Cofactor D 17).primeFactors (w20Kappa 17 ({3, 13} : Finset ℕ)) - w20Cross2 (w8Cofactor D 17).primeFactors 17 ≤ ((215 : ℚ) / 143) := by
        rw [hsuppE, hFE, hXE]; norm_num
      have hsumE := w19_sum_ge_of_threshold (D := w8Cofactor D 17) (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) (by norm_num) htE (w19_kappa_hyp_gen (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) hCEfacts) hBE
      have hcertE : (2 - ((1935360 : ℚ) / 1062347)) + (51 : ℚ) / (3187041 : ℚ) ≤ 17 * (((107520 : ℚ) / 62491) - ((215 : ℚ) / 143)) := by norm_num
      have hPsiN := w19_excess_bmid hexc ht hsumE hcertE (by norm_num) hDminN (by omega)
      exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
    · -- p* = 19
      have hltps : D.factorization 19 < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13).factorization 19 := by
        have hqf : (13).factorization 19 = 0 := by
          rw [(by norm_num : Nat.Prime 13).factorization, Finsupp.single_apply, if_neg (by norm_num : ¬ (13 : ℕ) = 19)]
        have e2 : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13).factorization 19 = (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization 19 := by
          rw [Nat.factorization_mul (by positivity) (by norm_num), Finsupp.add_apply, hqf, add_zero]
        rw [hexpD 19 (haqD 19 (by decide)), e2]
        exact hplt
      have hexc := w19_excess_at_of_lt (p := 19) (by norm_num) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hltps
      have hsuppE : (w8Cofactor D 19).primeFactors = ({3, 11, 17, 23, 13} : Finset ℕ) := by
        rw [w20_supp_cofactor (by norm_num) (by omega), hsuppD0]
        decide
      have htE : ((96768 : ℚ) / 55913) ≤ I (w8Cofactor D 19) := by
        have hLvE : ∀ p ∈ (w8Cofactor D 19).primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p ≤ (w8Cofactor D 19).factorization p := by
          intro p hp
          rw [hsuppE] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show 1 ≤ (w8Cofactor D 19).factorization 3
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (3 : ℕ) ≠ 19)]
            exact hLv 3 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 19).factorization 11
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (11 : ℕ) ≠ 19)]
            exact hLv 11 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 19).factorization 17
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (17 : ℕ) ≠ 19)]
            exact hLv 17 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 19).factorization 23
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (23 : ℕ) ≠ 19)]
            exact hLv 23 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 19).factorization 13
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (13 : ℕ) ≠ 19)]
            exact hLv 13 (by rw [hsuppD0]; decide)
        have hprod := w20_prod_f_le_I (D := w8Cofactor D 19) (w19_cofactor_ne (by norm_num) (by omega)) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) hLvE
        rw [hsuppE] at hprod
        have heval : (∏ p ∈ ({3, 11, 17, 23, 13} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((96768 : ℚ) / 55913) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hCEfacts : ∀ p ∈ ({3, 13} : Finset ℕ), (w8Cofactor D 19).factorization p ≤ 1 := by
        intro p hp
        fin_cases hp
        · rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (3 : ℕ) ≠ 19)]
          exact hb3
        · rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (13 : ℕ) ≠ 19)]
          omega
      have hFE : w20Fprod ({3, 11, 17, 23, 13} : Finset ℕ) (w20Kappa 19 ({3, 13} : Finset ℕ)) = ((4032 : ℚ) / 2431) := by
        norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
      have hXE : w20Cross2 ({3, 11, 17, 23, 13} : Finset ℕ) 19 = ((674 : ℚ) / 7293) := by
        unfold w20Cross2
        rw [show ((({3, 11, 17, 23, 13} : Finset ℕ)) ×ˢ (({3, 11, 17, 23, 13} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 17), (3, 13), (11, 17), (11, 13), (13, 17)} from by decide]
        norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
      have hBE : w20Fprod (w8Cofactor D 19).primeFactors (w20Kappa 19 ({3, 13} : Finset ℕ)) - w20Cross2 (w8Cofactor D 19).primeFactors 19 ≤ ((11422 : ℚ) / 7293) := by
        rw [hsuppE, hFE, hXE]; norm_num
      have hsumE := w19_sum_ge_of_threshold (D := w8Cofactor D 19) (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) (by norm_num) htE (w19_kappa_hyp_gen (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) hCEfacts) hBE
      have hcertE : (2 - ((1935360 : ℚ) / 1062347)) + (51 : ℚ) / (3187041 : ℚ) ≤ 19 * (((96768 : ℚ) / 55913) - ((11422 : ℚ) / 7293)) := by norm_num
      have hPsiN := w19_excess_bmid hexc ht hsumE hcertE (by norm_num) hDminN (by omega)
      exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
    · -- p* = 23
      have hltps : D.factorization 23 < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13).factorization 23 := by
        have hqf : (13).factorization 23 = 0 := by
          rw [(by norm_num : Nat.Prime 13).factorization, Finsupp.single_apply, if_neg (by norm_num : ¬ (13 : ℕ) = 23)]
        have e2 : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13).factorization 23 = (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization 23 := by
          rw [Nat.factorization_mul (by positivity) (by norm_num), Finsupp.add_apply, hqf, add_zero]
        rw [hexpD 23 (haqD 23 (by decide)), e2]
        exact hplt
      have hexc := w19_excess_at_of_lt (p := 23) (by norm_num) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hltps
      have hsuppE : (w8Cofactor D 23).primeFactors = ({3, 11, 17, 19, 13} : Finset ℕ) := by
        rw [w20_supp_cofactor (by norm_num) (by omega), hsuppD0]
        decide
      have htE : ((80640 : ℚ) / 46189) ≤ I (w8Cofactor D 23) := by
        have hLvE : ∀ p ∈ (w8Cofactor D 23).primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p ≤ (w8Cofactor D 23).factorization p := by
          intro p hp
          rw [hsuppE] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show 1 ≤ (w8Cofactor D 23).factorization 3
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (3 : ℕ) ≠ 23)]
            exact hLv 3 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 23).factorization 11
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (11 : ℕ) ≠ 23)]
            exact hLv 11 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 23).factorization 17
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (17 : ℕ) ≠ 23)]
            exact hLv 17 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 23).factorization 19
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (19 : ℕ) ≠ 23)]
            exact hLv 19 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 23).factorization 13
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (13 : ℕ) ≠ 23)]
            exact hLv 13 (by rw [hsuppD0]; decide)
        have hprod := w20_prod_f_le_I (D := w8Cofactor D 23) (w19_cofactor_ne (by norm_num) (by omega)) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) hLvE
        rw [hsuppE] at hprod
        have heval : (∏ p ∈ ({3, 11, 17, 19, 13} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((80640 : ℚ) / 46189) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hCEfacts : ∀ p ∈ ({3, 13} : Finset ℕ), (w8Cofactor D 23).factorization p ≤ 1 := by
        intro p hp
        fin_cases hp
        · rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (3 : ℕ) ≠ 23)]
          exact hb3
        · rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (13 : ℕ) ≠ 23)]
          omega
      have hFE : w20Fprod ({3, 11, 17, 19, 13} : Finset ℕ) (w20Kappa 23 ({3, 13} : Finset ℕ)) = ((80640 : ℚ) / 46189) := by
        norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
      have hXE : w20Cross2 ({3, 11, 17, 19, 13} : Finset ℕ) 23 = ((5630 : ℚ) / 46189) := by
        unfold w20Cross2
        rw [show ((({3, 11, 17, 19, 13} : Finset ℕ)) ×ˢ (({3, 11, 17, 19, 13} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 17), (3, 19), (3, 13), (11, 17), (11, 19), (11, 13), (17, 19), (13, 17), (13, 19)} from by decide]
        norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
      have hBE : w20Fprod (w8Cofactor D 23).primeFactors (w20Kappa 23 ({3, 13} : Finset ℕ)) - w20Cross2 (w8Cofactor D 23).primeFactors 23 ≤ ((5770 : ℚ) / 3553) := by
        rw [hsuppE, hFE, hXE]; norm_num
      have hsumE := w19_sum_ge_of_threshold (D := w8Cofactor D 23) (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) (by norm_num) htE (w19_kappa_hyp_gen (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) hCEfacts) hBE
      have hcertE : (2 - ((1935360 : ℚ) / 1062347)) + (51 : ℚ) / (3187041 : ℚ) ≤ 23 * (((80640 : ℚ) / 46189) - ((5770 : ℚ) / 3553)) := by norm_num
      have hPsiN := w19_excess_bmid hexc ht hsumE hcertE (by norm_num) hDminN (by omega)
      exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 29
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((4147200 : ℚ) / 2369851) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({3, 11, 17, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((4147200 : ℚ) / 2369851) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 7109553 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({3, 11, 17, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({3, 11, 17, 19, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({3, 11, 17, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p) = 7109553 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 10092 ≤ D := by
        have hED0 : w8Cofactor D 29 * 29 ^ D.factorization 29 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 29)
        have hres0 : 12 * 29 ≤ w8Cofactor D 29 :=
          hres 29 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 29 ^ 1 ≤ 29 ^ D.factorization 29 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 29 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 29) * 29 ^ 1 ≤ w8Cofactor D 29 * 29 ^ D.factorization 29 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 10092 = (12 * 29) * 29 ^ 1 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 29 * 29 ≤ D := by
        have hresq : 12 * 29 ≤ D' := by
          have h1 := hres 29 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 29 * 29 = 29 * (12 * 29) := by ring
          _ ≤ 29 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({3, 29} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
      · omega
    have hD'ltMc : D' < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := by
      have h1 : 29 * D' < 29 * (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) := by
        rw [← hDeq, Nat.mul_comm 29 (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e)]
        exact hDlt
      exact (Nat.mul_lt_mul_left (by norm_num)).mp h1
    obtain ⟨p, hpPV, hplt⟩ := w19_exists_lt_of_lt hD'dvdMc (by positivity) hD'0 (w19_supp_tupleB ha3 hb1 hc1 hd1 he1) hSeq hD'ltMc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
    rcases hpPV with rfl | rfl | rfl | rfl | rfl
    · -- p* = 3
      have hltps : D.factorization 3 < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29).factorization 3 := by
        have hqf : (29).factorization 3 = 0 := by
          rw [(by norm_num : Nat.Prime 29).factorization, Finsupp.single_apply, if_neg (by norm_num : ¬ (29 : ℕ) = 3)]
        have e2 : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29).factorization 3 = (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization 3 := by
          rw [Nat.factorization_mul (by positivity) (by norm_num), Finsupp.add_apply, hqf, add_zero]
        rw [hexpD 3 (haqD 3 (by decide)), e2]
        exact hplt
      have hexc := w19_excess_at_of_lt (p := 3) (by norm_num) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hltps
      have hsuppE : (w8Cofactor D 3).primeFactors = ({11, 17, 19, 23, 29} : Finset ℕ) := by
        rw [w20_supp_cofactor (by norm_num) (by omega), hsuppD0]
        decide
      have htE : ((3110400 : ℚ) / 2369851) ≤ I (w8Cofactor D 3) := by
        have hLvE : ∀ p ∈ (w8Cofactor D 3).primeFactors, (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p ≤ (w8Cofactor D 3).factorization p := by
          intro p hp
          rw [hsuppE] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show 1 ≤ (w8Cofactor D 3).factorization 11
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (11 : ℕ) ≠ 3)]
            exact hLv 11 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 3).factorization 17
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (17 : ℕ) ≠ 3)]
            exact hLv 17 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 3).factorization 19
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (19 : ℕ) ≠ 3)]
            exact hLv 19 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 3).factorization 23
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (23 : ℕ) ≠ 3)]
            exact hLv 23 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 3).factorization 29
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (29 : ℕ) ≠ 3)]
            exact hLv 29 (by rw [hsuppD0]; decide)
        have hprod := w20_prod_f_le_I (D := w8Cofactor D 3) (w19_cofactor_ne (by norm_num) (by omega)) (L := fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) hLvE
        rw [hsuppE] at hprod
        have heval : (∏ p ∈ ({11, 17, 19, 23, 29} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((3110400 : ℚ) / 2369851) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hCEfacts : ∀ p ∈ ({29} : Finset ℕ), (w8Cofactor D 3).factorization p ≤ 1 := by
        intro p hp
        fin_cases hp
        · rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (29 : ℕ) ≠ 3)]
          omega
      have hFE : w20Fprod ({11, 17, 19, 23, 29} : Finset ℕ) (w20Kappa 3 ({29} : Finset ℕ)) = (1 : ℚ) := by
        norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
      have hXE : w20Cross2 ({11, 17, 19, 23, 29} : Finset ℕ) 3 = (0 : ℚ) := by
        unfold w20Cross2
        rw [show ((({11, 17, 19, 23, 29} : Finset ℕ)) ×ˢ (({11, 17, 19, 23, 29} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
        norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
      have hBE : w20Fprod (w8Cofactor D 3).primeFactors (w20Kappa 3 ({29} : Finset ℕ)) - w20Cross2 (w8Cofactor D 3).primeFactors 3 ≤ (1 : ℚ) := by
        rw [hsuppE, hFE, hXE]; norm_num
      have hsumE := w19_sum_ge_of_threshold (D := w8Cofactor D 3) (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) (by norm_num) htE (w19_kappa_hyp_gen (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) hCEfacts) hBE
      have hcertE : (2 - ((4147200 : ℚ) / 2369851)) + (51 : ℚ) / (7109553 : ℚ) ≤ 3 * (((3110400 : ℚ) / 2369851) - (1 : ℚ)) := by norm_num
      have hPsiN := w19_excess_bmid hexc ht hsumE hcertE (by norm_num) hDminN (by omega)
      exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
    · -- p* = 11
      have hltps : D.factorization 11 < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29).factorization 11 := by
        have hqf : (29).factorization 11 = 0 := by
          rw [(by norm_num : Nat.Prime 29).factorization, Finsupp.single_apply, if_neg (by norm_num : ¬ (29 : ℕ) = 11)]
        have e2 : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29).factorization 11 = (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization 11 := by
          rw [Nat.factorization_mul (by positivity) (by norm_num), Finsupp.add_apply, hqf, add_zero]
        rw [hexpD 11 (haqD 11 (by decide)), e2]
        exact hplt
      have hexc := w19_excess_at_of_lt (p := 11) (by norm_num) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hltps
      have hsuppE : (w8Cofactor D 11).primeFactors = ({3, 17, 19, 23, 29} : Finset ℕ) := by
        rw [w20_supp_cofactor (by norm_num) (by omega), hsuppD0]
        decide
      have htE : ((345600 : ℚ) / 215441) ≤ I (w8Cofactor D 11) := by
        have hLvE : ∀ p ∈ (w8Cofactor D 11).primeFactors, (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p ≤ (w8Cofactor D 11).factorization p := by
          intro p hp
          rw [hsuppE] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show 1 ≤ (w8Cofactor D 11).factorization 3
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (3 : ℕ) ≠ 11)]
            exact hLv 3 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 11).factorization 17
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (17 : ℕ) ≠ 11)]
            exact hLv 17 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 11).factorization 19
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (19 : ℕ) ≠ 11)]
            exact hLv 19 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 11).factorization 23
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (23 : ℕ) ≠ 11)]
            exact hLv 23 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 11).factorization 29
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (29 : ℕ) ≠ 11)]
            exact hLv 29 (by rw [hsuppD0]; decide)
        have hprod := w20_prod_f_le_I (D := w8Cofactor D 11) (w19_cofactor_ne (by norm_num) (by omega)) (L := fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) hLvE
        rw [hsuppE] at hprod
        have heval : (∏ p ∈ ({3, 17, 19, 23, 29} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((345600 : ℚ) / 215441) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hCEfacts : ∀ p ∈ ({3, 29} : Finset ℕ), (w8Cofactor D 11).factorization p ≤ 1 := by
        intro p hp
        fin_cases hp
        · rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (3 : ℕ) ≠ 11)]
          exact hb3
        · rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (29 : ℕ) ≠ 11)]
          omega
      have hFE : w20Fprod ({3, 17, 19, 23, 29} : Finset ℕ) (w20Kappa 11 ({3, 29} : Finset ℕ)) = ((4 : ℚ) / 3) := by
        norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
      have hXE : w20Cross2 ({3, 17, 19, 23, 29} : Finset ℕ) 11 = (0 : ℚ) := by
        unfold w20Cross2
        rw [show ((({3, 17, 19, 23, 29} : Finset ℕ)) ×ˢ (({3, 17, 19, 23, 29} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
        norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
      have hBE : w20Fprod (w8Cofactor D 11).primeFactors (w20Kappa 11 ({3, 29} : Finset ℕ)) - w20Cross2 (w8Cofactor D 11).primeFactors 11 ≤ ((4 : ℚ) / 3) := by
        rw [hsuppE, hFE, hXE]; norm_num
      have hsumE := w19_sum_ge_of_threshold (D := w8Cofactor D 11) (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) (by norm_num) htE (w19_kappa_hyp_gen (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) hCEfacts) hBE
      have hcertE : (2 - ((4147200 : ℚ) / 2369851)) + (51 : ℚ) / (7109553 : ℚ) ≤ 11 * (((345600 : ℚ) / 215441) - ((4 : ℚ) / 3)) := by norm_num
      have hPsiN := w19_excess_bmid hexc ht hsumE hcertE (by norm_num) hDminN (by omega)
      exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
    · -- p* = 17
      have hltps : D.factorization 17 < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29).factorization 17 := by
        have hqf : (29).factorization 17 = 0 := by
          rw [(by norm_num : Nat.Prime 29).factorization, Finsupp.single_apply, if_neg (by norm_num : ¬ (29 : ℕ) = 17)]
        have e2 : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29).factorization 17 = (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization 17 := by
          rw [Nat.factorization_mul (by positivity) (by norm_num), Finsupp.add_apply, hqf, add_zero]
        rw [hexpD 17 (haqD 17 (by decide)), e2]
        exact hplt
      have hexc := w19_excess_at_of_lt (p := 17) (by norm_num) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hltps
      have hsuppE : (w8Cofactor D 17).primeFactors = ({3, 11, 19, 23, 29} : Finset ℕ) := by
        rw [w20_supp_cofactor (by norm_num) (by omega), hsuppD0]
        decide
      have htE : ((230400 : ℚ) / 139403) ≤ I (w8Cofactor D 17) := by
        have hLvE : ∀ p ∈ (w8Cofactor D 17).primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p ≤ (w8Cofactor D 17).factorization p := by
          intro p hp
          rw [hsuppE] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show 1 ≤ (w8Cofactor D 17).factorization 3
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (3 : ℕ) ≠ 17)]
            exact hLv 3 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 17).factorization 11
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (11 : ℕ) ≠ 17)]
            exact hLv 11 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 17).factorization 19
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (19 : ℕ) ≠ 17)]
            exact hLv 19 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 17).factorization 23
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (23 : ℕ) ≠ 17)]
            exact hLv 23 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 17).factorization 29
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (29 : ℕ) ≠ 17)]
            exact hLv 29 (by rw [hsuppD0]; decide)
        have hprod := w20_prod_f_le_I (D := w8Cofactor D 17) (w19_cofactor_ne (by norm_num) (by omega)) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) hLvE
        rw [hsuppE] at hprod
        have heval : (∏ p ∈ ({3, 11, 19, 23, 29} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((230400 : ℚ) / 139403) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hCEfacts : ∀ p ∈ ({3, 29} : Finset ℕ), (w8Cofactor D 17).factorization p ≤ 1 := by
        intro p hp
        fin_cases hp
        · rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (3 : ℕ) ≠ 17)]
          exact hb3
        · rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (29 : ℕ) ≠ 17)]
          omega
      have hFE : w20Fprod ({3, 11, 19, 23, 29} : Finset ℕ) (w20Kappa 17 ({3, 29} : Finset ℕ)) = ((16 : ℚ) / 11) := by
        norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
      have hXE : w20Cross2 ({3, 11, 19, 23, 29} : Finset ℕ) 17 = ((1 : ℚ) / 33) := by
        unfold w20Cross2
        rw [show ((({3, 11, 19, 23, 29} : Finset ℕ)) ×ˢ (({3, 11, 19, 23, 29} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
        norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
      have hBE : w20Fprod (w8Cofactor D 17).primeFactors (w20Kappa 17 ({3, 29} : Finset ℕ)) - w20Cross2 (w8Cofactor D 17).primeFactors 17 ≤ ((47 : ℚ) / 33) := by
        rw [hsuppE, hFE, hXE]; norm_num
      have hsumE := w19_sum_ge_of_threshold (D := w8Cofactor D 17) (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) (by norm_num) htE (w19_kappa_hyp_gen (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) hCEfacts) hBE
      have hcertE : (2 - ((4147200 : ℚ) / 2369851)) + (51 : ℚ) / (7109553 : ℚ) ≤ 17 * (((230400 : ℚ) / 139403) - ((47 : ℚ) / 33)) := by norm_num
      have hPsiN := w19_excess_bmid hexc ht hsumE hcertE (by norm_num) hDminN (by omega)
      exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
    · -- p* = 19
      have hltps : D.factorization 19 < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29).factorization 19 := by
        have hqf : (29).factorization 19 = 0 := by
          rw [(by norm_num : Nat.Prime 29).factorization, Finsupp.single_apply, if_neg (by norm_num : ¬ (29 : ℕ) = 19)]
        have e2 : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29).factorization 19 = (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization 19 := by
          rw [Nat.factorization_mul (by positivity) (by norm_num), Finsupp.add_apply, hqf, add_zero]
        rw [hexpD 19 (haqD 19 (by decide)), e2]
        exact hplt
      have hexc := w19_excess_at_of_lt (p := 19) (by norm_num) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hltps
      have hsuppE : (w8Cofactor D 19).primeFactors = ({3, 11, 17, 23, 29} : Finset ℕ) := by
        rw [w20_supp_cofactor (by norm_num) (by omega), hsuppD0]
        decide
      have htE : ((207360 : ℚ) / 124729) ≤ I (w8Cofactor D 19) := by
        have hLvE : ∀ p ∈ (w8Cofactor D 19).primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p ≤ (w8Cofactor D 19).factorization p := by
          intro p hp
          rw [hsuppE] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show 1 ≤ (w8Cofactor D 19).factorization 3
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (3 : ℕ) ≠ 19)]
            exact hLv 3 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 19).factorization 11
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (11 : ℕ) ≠ 19)]
            exact hLv 11 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 19).factorization 17
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (17 : ℕ) ≠ 19)]
            exact hLv 17 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 19).factorization 23
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (23 : ℕ) ≠ 19)]
            exact hLv 23 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 19).factorization 29
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (29 : ℕ) ≠ 19)]
            exact hLv 29 (by rw [hsuppD0]; decide)
        have hprod := w20_prod_f_le_I (D := w8Cofactor D 19) (w19_cofactor_ne (by norm_num) (by omega)) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) hLvE
        rw [hsuppE] at hprod
        have heval : (∏ p ∈ ({3, 11, 17, 23, 29} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((207360 : ℚ) / 124729) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hCEfacts : ∀ p ∈ ({3, 29} : Finset ℕ), (w8Cofactor D 19).factorization p ≤ 1 := by
        intro p hp
        fin_cases hp
        · rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (3 : ℕ) ≠ 19)]
          exact hb3
        · rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (29 : ℕ) ≠ 19)]
          omega
      have hFE : w20Fprod ({3, 11, 17, 23, 29} : Finset ℕ) (w20Kappa 19 ({3, 29} : Finset ℕ)) = ((288 : ℚ) / 187) := by
        norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
      have hXE : w20Cross2 ({3, 11, 17, 23, 29} : Finset ℕ) 19 = ((31 : ℚ) / 561) := by
        unfold w20Cross2
        rw [show ((({3, 11, 17, 23, 29} : Finset ℕ)) ×ˢ (({3, 11, 17, 23, 29} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 17), (11, 17)} from by decide]
        norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
      have hBE : w20Fprod (w8Cofactor D 19).primeFactors (w20Kappa 19 ({3, 29} : Finset ℕ)) - w20Cross2 (w8Cofactor D 19).primeFactors 19 ≤ ((49 : ℚ) / 33) := by
        rw [hsuppE, hFE, hXE]; norm_num
      have hsumE := w19_sum_ge_of_threshold (D := w8Cofactor D 19) (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) (by norm_num) htE (w19_kappa_hyp_gen (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) hCEfacts) hBE
      have hcertE : (2 - ((4147200 : ℚ) / 2369851)) + (51 : ℚ) / (7109553 : ℚ) ≤ 19 * (((207360 : ℚ) / 124729) - ((49 : ℚ) / 33)) := by norm_num
      have hPsiN := w19_excess_bmid hexc ht hsumE hcertE (by norm_num) hDminN (by omega)
      exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
    · -- p* = 23
      have hltps : D.factorization 23 < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29).factorization 23 := by
        have hqf : (29).factorization 23 = 0 := by
          rw [(by norm_num : Nat.Prime 29).factorization, Finsupp.single_apply, if_neg (by norm_num : ¬ (29 : ℕ) = 23)]
        have e2 : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29).factorization 23 = (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization 23 := by
          rw [Nat.factorization_mul (by positivity) (by norm_num), Finsupp.add_apply, hqf, add_zero]
        rw [hexpD 23 (haqD 23 (by decide)), e2]
        exact hplt
      have hexc := w19_excess_at_of_lt (p := 23) (by norm_num) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hltps
      have hsuppE : (w8Cofactor D 23).primeFactors = ({3, 11, 17, 19, 29} : Finset ℕ) := by
        rw [w20_supp_cofactor (by norm_num) (by omega), hsuppD0]
        decide
      have htE : ((172800 : ℚ) / 103037) ≤ I (w8Cofactor D 23) := by
        have hLvE : ∀ p ∈ (w8Cofactor D 23).primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) p ≤ (w8Cofactor D 23).factorization p := by
          intro p hp
          rw [hsuppE] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show 1 ≤ (w8Cofactor D 23).factorization 3
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (3 : ℕ) ≠ 23)]
            exact hLv 3 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 23).factorization 11
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (11 : ℕ) ≠ 23)]
            exact hLv 11 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 23).factorization 17
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (17 : ℕ) ≠ 23)]
            exact hLv 17 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 23).factorization 19
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (19 : ℕ) ≠ 23)]
            exact hLv 19 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 23).factorization 29
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (29 : ℕ) ≠ 23)]
            exact hLv 29 (by rw [hsuppD0]; decide)
        have hprod := w20_prod_f_le_I (D := w8Cofactor D 23) (w19_cofactor_ne (by norm_num) (by omega)) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) hLvE
        rw [hsuppE] at hprod
        have heval : (∏ p ∈ ({3, 11, 17, 19, 29} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((172800 : ℚ) / 103037) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hCEfacts : ∀ p ∈ ({3, 29} : Finset ℕ), (w8Cofactor D 23).factorization p ≤ 1 := by
        intro p hp
        fin_cases hp
        · rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (3 : ℕ) ≠ 23)]
          exact hb3
        · rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (29 : ℕ) ≠ 23)]
          omega
      have hFE : w20Fprod ({3, 11, 17, 19, 29} : Finset ℕ) (w20Kappa 23 ({3, 29} : Finset ℕ)) = ((5760 : ℚ) / 3553) := by
        norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
      have hXE : w20Cross2 ({3, 11, 17, 19, 29} : Finset ℕ) 23 = ((860 : ℚ) / 10659) := by
        unfold w20Cross2
        rw [show ((({3, 11, 17, 19, 29} : Finset ℕ)) ×ˢ (({3, 11, 17, 19, 29} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 17), (3, 19), (11, 17), (11, 19), (17, 19)} from by decide]
        norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
      have hBE : w20Fprod (w8Cofactor D 23).primeFactors (w20Kappa 23 ({3, 29} : Finset ℕ)) - w20Cross2 (w8Cofactor D 23).primeFactors 23 ≤ ((16420 : ℚ) / 10659) := by
        rw [hsuppE, hFE, hXE]; norm_num
      have hsumE := w19_sum_ge_of_threshold (D := w8Cofactor D 23) (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) (by norm_num) htE (w19_kappa_hyp_gen (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) hCEfacts) hBE
      have hcertE : (2 - ((4147200 : ℚ) / 2369851)) + (51 : ℚ) / (7109553 : ℚ) ≤ 23 * (((172800 : ℚ) / 103037) - ((16420 : ℚ) / 10659)) := by norm_num
      have hPsiN := w19_excess_bmid hexc ht hsumE hcertE (by norm_num) hDminN (by omega)
      exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_0_b2 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({3, 11, 17, 19, 23} : Finset ℕ)) (hb3 : ¬ D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hqD' : ¬ q ∣ D' := fun h => hqM (dvd_trans h hD'dvdMc)
  have hvq1 : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
    intro s hs
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 11, 17, 19, 23} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqPV : q ∉ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsB] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hcofDq : w8Cofactor D q = D' := by
    unfold w8Cofactor
    rw [hvq1, pow_one, hDeq]
    exact Nat.mul_div_cancel_left D' hq.pos
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 5
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((179712 : ℚ) / 81719) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({3, 11, 17, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((179712 : ℚ) / 81719) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    exfalso
    have hIlt : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 (by omega)
    linarith [ht, hIlt]
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 7
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((1198080 : ℚ) / 572033) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 7 ({3, 11, 17, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((1198080 : ℚ) / 572033) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    exfalso
    have hIlt : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 (by omega)
    linarith [ht, hIlt]
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 13
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((161280 : ℚ) / 81719) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 13 ({3, 11, 17, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((161280 : ℚ) / 81719) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 9561123 ≤ D := by
      have hprodle : (∏ p ∈ (insert 13 ({3, 11, 17, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 13 ({3, 11, 17, 19, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 13 ({3, 11, 17, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 9561123 := by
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
      have h12q : 12 * 13 * 13 ≤ D := by
        have hresq : 12 * 13 ≤ D' := by
          have h1 := hres 13 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 13 * 13 = 13 * (12 * 13) := by ring
          _ ≤ 13 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({13} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hD'ltMc : D' < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := by
      have h1 : 13 * D' < 13 * (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) := by
        rw [← hDeq, Nat.mul_comm 13 (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e)]
        exact hDlt
      exact (Nat.mul_lt_mul_left (by norm_num)).mp h1
    obtain ⟨p, hpPV, hplt⟩ := w19_exists_lt_of_lt hD'dvdMc (by positivity) hD'0 (w19_supp_tupleB ha3 hb1 hc1 hd1 he1) hSeq hD'ltMc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
    rcases hpPV with rfl | rfl | rfl | rfl | rfl
    · -- p* = 3
      have hltps : D.factorization 3 < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13).factorization 3 := by
        have hqf : (13).factorization 3 = 0 := by
          rw [(by norm_num : Nat.Prime 13).factorization, Finsupp.single_apply, if_neg (by norm_num : ¬ (13 : ℕ) = 3)]
        have e2 : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13).factorization 3 = (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization 3 := by
          rw [Nat.factorization_mul (by positivity) (by norm_num), Finsupp.add_apply, hqf, add_zero]
        rw [hexpD 3 (haqD 3 (by decide)), e2]
        exact hplt
      have hexc := w19_excess_at_of_lt (p := 3) (by norm_num) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hltps
      have hsuppE : (w8Cofactor D 3).primeFactors = ({11, 17, 19, 23, 13} : Finset ℕ) := by
        rw [w20_supp_cofactor (by norm_num) (by omega), hsuppD0]
        decide
      have htE : ((1451520 : ℚ) / 1062347) ≤ I (w8Cofactor D 3) := by
        have hLvE : ∀ p ∈ (w8Cofactor D 3).primeFactors, (fun p => if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ (w8Cofactor D 3).factorization p := by
          intro p hp
          rw [hsuppE] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show 1 ≤ (w8Cofactor D 3).factorization 11
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (11 : ℕ) ≠ 3)]
            exact hLv 11 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 3).factorization 17
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (17 : ℕ) ≠ 3)]
            exact hLv 17 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 3).factorization 19
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (19 : ℕ) ≠ 3)]
            exact hLv 19 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 3).factorization 23
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (23 : ℕ) ≠ 3)]
            exact hLv 23 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 3).factorization 13
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (13 : ℕ) ≠ 3)]
            exact hLv 13 (by rw [hsuppD0]; decide)
        have hprod := w20_prod_f_le_I (D := w8Cofactor D 3) (w19_cofactor_ne (by norm_num) (by omega)) (L := fun p => if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLvE
        rw [hsuppE] at hprod
        have heval : (∏ p ∈ ({11, 17, 19, 23, 13} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((1451520 : ℚ) / 1062347) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hCEfacts : ∀ p ∈ ({13} : Finset ℕ), (w8Cofactor D 3).factorization p ≤ 1 := by
        intro p hp
        fin_cases hp
        · rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (13 : ℕ) ≠ 3)]
          omega
      have hFE : w20Fprod ({11, 17, 19, 23, 13} : Finset ℕ) (w20Kappa 3 ({13} : Finset ℕ)) = (1 : ℚ) := by
        norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
      have hXE : w20Cross2 ({11, 17, 19, 23, 13} : Finset ℕ) 3 = (0 : ℚ) := by
        unfold w20Cross2
        rw [show ((({11, 17, 19, 23, 13} : Finset ℕ)) ×ˢ (({11, 17, 19, 23, 13} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
        norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
      have hBE : w20Fprod (w8Cofactor D 3).primeFactors (w20Kappa 3 ({13} : Finset ℕ)) - w20Cross2 (w8Cofactor D 3).primeFactors 3 ≤ (1 : ℚ) := by
        rw [hsuppE, hFE, hXE]; norm_num
      have hsumE := w19_sum_ge_of_threshold (D := w8Cofactor D 3) (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) (by norm_num) htE (w19_kappa_hyp_gen (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) hCEfacts) hBE
      have hcertE : (2 - ((161280 : ℚ) / 81719)) + (51 : ℚ) / (9561123 : ℚ) ≤ 3 * (((1451520 : ℚ) / 1062347) - (1 : ℚ)) := by norm_num
      have hPsiN := w19_excess_bmid hexc ht hsumE hcertE (by norm_num) hDminN (by omega)
      exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
    · -- p* = 11
      have hltps : D.factorization 11 < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13).factorization 11 := by
        have hqf : (13).factorization 11 = 0 := by
          rw [(by norm_num : Nat.Prime 13).factorization, Finsupp.single_apply, if_neg (by norm_num : ¬ (13 : ℕ) = 11)]
        have e2 : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13).factorization 11 = (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization 11 := by
          rw [Nat.factorization_mul (by positivity) (by norm_num), Finsupp.add_apply, hqf, add_zero]
        rw [hexpD 11 (haqD 11 (by decide)), e2]
        exact hplt
      have hexc := w19_excess_at_of_lt (p := 11) (by norm_num) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hltps
      have hsuppE : (w8Cofactor D 11).primeFactors = ({3, 17, 19, 23, 13} : Finset ℕ) := by
        rw [w20_supp_cofactor (by norm_num) (by omega), hsuppD0]
        decide
      have htE : ((13440 : ℚ) / 7429) ≤ I (w8Cofactor D 11) := by
        have hLvE : ∀ p ∈ (w8Cofactor D 11).primeFactors, (fun p => if p = 3 then 2 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ (w8Cofactor D 11).factorization p := by
          intro p hp
          rw [hsuppE] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show 2 ≤ (w8Cofactor D 11).factorization 3
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (3 : ℕ) ≠ 11)]
            exact hLv 3 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 11).factorization 17
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (17 : ℕ) ≠ 11)]
            exact hLv 17 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 11).factorization 19
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (19 : ℕ) ≠ 11)]
            exact hLv 19 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 11).factorization 23
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (23 : ℕ) ≠ 11)]
            exact hLv 23 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 11).factorization 13
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (13 : ℕ) ≠ 11)]
            exact hLv 13 (by rw [hsuppD0]; decide)
        have hprod := w20_prod_f_le_I (D := w8Cofactor D 11) (w19_cofactor_ne (by norm_num) (by omega)) (L := fun p => if p = 3 then 2 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLvE
        rw [hsuppE] at hprod
        have heval : (∏ p ∈ ({3, 17, 19, 23, 13} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((13440 : ℚ) / 7429) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hCEfacts : ∀ p ∈ ({13} : Finset ℕ), (w8Cofactor D 11).factorization p ≤ 1 := by
        intro p hp
        fin_cases hp
        · rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (13 : ℕ) ≠ 11)]
          omega
      have hFE : w20Fprod ({3, 17, 19, 23, 13} : Finset ℕ) (w20Kappa 11 ({13} : Finset ℕ)) = ((13 : ℚ) / 9) := by
        norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
      have hXE : w20Cross2 ({3, 17, 19, 23, 13} : Finset ℕ) 11 = (0 : ℚ) := by
        unfold w20Cross2
        rw [show ((({3, 17, 19, 23, 13} : Finset ℕ)) ×ˢ (({3, 17, 19, 23, 13} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
        norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
      have hBE : w20Fprod (w8Cofactor D 11).primeFactors (w20Kappa 11 ({13} : Finset ℕ)) - w20Cross2 (w8Cofactor D 11).primeFactors 11 ≤ ((13 : ℚ) / 9) := by
        rw [hsuppE, hFE, hXE]; norm_num
      have hsumE := w19_sum_ge_of_threshold (D := w8Cofactor D 11) (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) (by norm_num) htE (w19_kappa_hyp_gen (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) hCEfacts) hBE
      have hcertE : (2 - ((161280 : ℚ) / 81719)) + (51 : ℚ) / (9561123 : ℚ) ≤ 11 * (((13440 : ℚ) / 7429) - ((13 : ℚ) / 9)) := by norm_num
      have hPsiN := w19_excess_bmid hexc ht hsumE hcertE (by norm_num) hDminN (by omega)
      exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
    · -- p* = 17
      have hltps : D.factorization 17 < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13).factorization 17 := by
        have hqf : (13).factorization 17 = 0 := by
          rw [(by norm_num : Nat.Prime 13).factorization, Finsupp.single_apply, if_neg (by norm_num : ¬ (13 : ℕ) = 17)]
        have e2 : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13).factorization 17 = (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization 17 := by
          rw [Nat.factorization_mul (by positivity) (by norm_num), Finsupp.add_apply, hqf, add_zero]
        rw [hexpD 17 (haqD 17 (by decide)), e2]
        exact hplt
      have hexc := w19_excess_at_of_lt (p := 17) (by norm_num) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hltps
      have hsuppE : (w8Cofactor D 17).primeFactors = ({3, 11, 19, 23, 13} : Finset ℕ) := by
        rw [w20_supp_cofactor (by norm_num) (by omega), hsuppD0]
        decide
      have htE : ((8960 : ℚ) / 4807) ≤ I (w8Cofactor D 17) := by
        have hLvE : ∀ p ∈ (w8Cofactor D 17).primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ (w8Cofactor D 17).factorization p := by
          intro p hp
          rw [hsuppE] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show 2 ≤ (w8Cofactor D 17).factorization 3
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (3 : ℕ) ≠ 17)]
            exact hLv 3 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 17).factorization 11
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (11 : ℕ) ≠ 17)]
            exact hLv 11 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 17).factorization 19
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (19 : ℕ) ≠ 17)]
            exact hLv 19 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 17).factorization 23
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (23 : ℕ) ≠ 17)]
            exact hLv 23 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 17).factorization 13
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (13 : ℕ) ≠ 17)]
            exact hLv 13 (by rw [hsuppD0]; decide)
        have hprod := w20_prod_f_le_I (D := w8Cofactor D 17) (w19_cofactor_ne (by norm_num) (by omega)) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLvE
        rw [hsuppE] at hprod
        have heval : (∏ p ∈ ({3, 11, 19, 23, 13} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((8960 : ℚ) / 4807) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hCEfacts : ∀ p ∈ ({13} : Finset ℕ), (w8Cofactor D 17).factorization p ≤ 1 := by
        intro p hp
        fin_cases hp
        · rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (13 : ℕ) ≠ 17)]
          omega
      have hFE : w20Fprod ({3, 11, 19, 23, 13} : Finset ℕ) (w20Kappa 17 ({13} : Finset ℕ)) = ((56 : ℚ) / 33) := by
        norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
      have hXE : w20Cross2 ({3, 11, 19, 23, 13} : Finset ℕ) 17 = ((9 : ℚ) / 143) := by
        unfold w20Cross2
        rw [show ((({3, 11, 19, 23, 13} : Finset ℕ)) ×ˢ (({3, 11, 19, 23, 13} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11), (3, 13), (11, 13)} from by decide]
        norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
      have hBE : w20Fprod (w8Cofactor D 17).primeFactors (w20Kappa 17 ({13} : Finset ℕ)) - w20Cross2 (w8Cofactor D 17).primeFactors 17 ≤ ((701 : ℚ) / 429) := by
        rw [hsuppE, hFE, hXE]; norm_num
      have hsumE := w19_sum_ge_of_threshold (D := w8Cofactor D 17) (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) (by norm_num) htE (w19_kappa_hyp_gen (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) hCEfacts) hBE
      have hcertE : (2 - ((161280 : ℚ) / 81719)) + (51 : ℚ) / (9561123 : ℚ) ≤ 17 * (((8960 : ℚ) / 4807) - ((701 : ℚ) / 429)) := by norm_num
      have hPsiN := w19_excess_bmid hexc ht hsumE hcertE (by norm_num) hDminN (by omega)
      exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
    · -- p* = 19
      have hltps : D.factorization 19 < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13).factorization 19 := by
        have hqf : (13).factorization 19 = 0 := by
          rw [(by norm_num : Nat.Prime 13).factorization, Finsupp.single_apply, if_neg (by norm_num : ¬ (13 : ℕ) = 19)]
        have e2 : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13).factorization 19 = (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization 19 := by
          rw [Nat.factorization_mul (by positivity) (by norm_num), Finsupp.add_apply, hqf, add_zero]
        rw [hexpD 19 (haqD 19 (by decide)), e2]
        exact hplt
      have hexc := w19_excess_at_of_lt (p := 19) (by norm_num) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hltps
      have hsuppE : (w8Cofactor D 19).primeFactors = ({3, 11, 17, 23, 13} : Finset ℕ) := by
        rw [w20_supp_cofactor (by norm_num) (by omega), hsuppD0]
        decide
      have htE : ((8064 : ℚ) / 4301) ≤ I (w8Cofactor D 19) := by
        have hLvE : ∀ p ∈ (w8Cofactor D 19).primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p ≤ (w8Cofactor D 19).factorization p := by
          intro p hp
          rw [hsuppE] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show 2 ≤ (w8Cofactor D 19).factorization 3
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (3 : ℕ) ≠ 19)]
            exact hLv 3 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 19).factorization 11
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (11 : ℕ) ≠ 19)]
            exact hLv 11 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 19).factorization 17
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (17 : ℕ) ≠ 19)]
            exact hLv 17 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 19).factorization 23
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (23 : ℕ) ≠ 19)]
            exact hLv 23 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 19).factorization 13
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (13 : ℕ) ≠ 19)]
            exact hLv 13 (by rw [hsuppD0]; decide)
        have hprod := w20_prod_f_le_I (D := w8Cofactor D 19) (w19_cofactor_ne (by norm_num) (by omega)) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) hLvE
        rw [hsuppE] at hprod
        have heval : (∏ p ∈ ({3, 11, 17, 23, 13} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((8064 : ℚ) / 4301) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hCEfacts : ∀ p ∈ ({13} : Finset ℕ), (w8Cofactor D 19).factorization p ≤ 1 := by
        intro p hp
        fin_cases hp
        · rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (13 : ℕ) ≠ 19)]
          omega
      have hFE : w20Fprod ({3, 11, 17, 23, 13} : Finset ℕ) (w20Kappa 19 ({13} : Finset ℕ)) = ((336 : ℚ) / 187) := by
        norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
      have hXE : w20Cross2 ({3, 11, 17, 23, 13} : Finset ℕ) 19 = ((674 : ℚ) / 7293) := by
        unfold w20Cross2
        rw [show ((({3, 11, 17, 23, 13} : Finset ℕ)) ×ˢ (({3, 11, 17, 23, 13} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 17), (3, 13), (11, 17), (11, 13), (13, 17)} from by decide]
        norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
      have hBE : w20Fprod (w8Cofactor D 19).primeFactors (w20Kappa 19 ({13} : Finset ℕ)) - w20Cross2 (w8Cofactor D 19).primeFactors 19 ≤ ((1130 : ℚ) / 663) := by
        rw [hsuppE, hFE, hXE]; norm_num
      have hsumE := w19_sum_ge_of_threshold (D := w8Cofactor D 19) (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) (by norm_num) htE (w19_kappa_hyp_gen (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) hCEfacts) hBE
      have hcertE : (2 - ((161280 : ℚ) / 81719)) + (51 : ℚ) / (9561123 : ℚ) ≤ 19 * (((8064 : ℚ) / 4301) - ((1130 : ℚ) / 663)) := by norm_num
      have hPsiN := w19_excess_bmid hexc ht hsumE hcertE (by norm_num) hDminN (by omega)
      exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
    · -- p* = 23
      have hltps : D.factorization 23 < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13).factorization 23 := by
        have hqf : (13).factorization 23 = 0 := by
          rw [(by norm_num : Nat.Prime 13).factorization, Finsupp.single_apply, if_neg (by norm_num : ¬ (13 : ℕ) = 23)]
        have e2 : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13).factorization 23 = (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization 23 := by
          rw [Nat.factorization_mul (by positivity) (by norm_num), Finsupp.add_apply, hqf, add_zero]
        rw [hexpD 23 (haqD 23 (by decide)), e2]
        exact hplt
      have hexc := w19_excess_at_of_lt (p := 23) (by norm_num) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hltps
      have hsuppE : (w8Cofactor D 23).primeFactors = ({3, 11, 17, 19, 13} : Finset ℕ) := by
        rw [w20_supp_cofactor (by norm_num) (by omega), hsuppD0]
        decide
      have htE : ((6720 : ℚ) / 3553) ≤ I (w8Cofactor D 23) := by
        have hLvE : ∀ p ∈ (w8Cofactor D 23).primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p ≤ (w8Cofactor D 23).factorization p := by
          intro p hp
          rw [hsuppE] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show 2 ≤ (w8Cofactor D 23).factorization 3
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (3 : ℕ) ≠ 23)]
            exact hLv 3 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 23).factorization 11
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (11 : ℕ) ≠ 23)]
            exact hLv 11 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 23).factorization 17
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (17 : ℕ) ≠ 23)]
            exact hLv 17 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 23).factorization 19
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (19 : ℕ) ≠ 23)]
            exact hLv 19 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 23).factorization 13
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (13 : ℕ) ≠ 23)]
            exact hLv 13 (by rw [hsuppD0]; decide)
        have hprod := w20_prod_f_le_I (D := w8Cofactor D 23) (w19_cofactor_ne (by norm_num) (by omega)) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) hLvE
        rw [hsuppE] at hprod
        have heval : (∏ p ∈ ({3, 11, 17, 19, 13} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((6720 : ℚ) / 3553) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hCEfacts : ∀ p ∈ ({13} : Finset ℕ), (w8Cofactor D 23).factorization p ≤ 1 := by
        intro p hp
        fin_cases hp
        · rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (13 : ℕ) ≠ 23)]
          omega
      have hFE : w20Fprod ({3, 11, 17, 19, 13} : Finset ℕ) (w20Kappa 23 ({13} : Finset ℕ)) = ((6720 : ℚ) / 3553) := by
        norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
      have hXE : w20Cross2 ({3, 11, 17, 19, 13} : Finset ℕ) 23 = ((5630 : ℚ) / 46189) := by
        unfold w20Cross2
        rw [show ((({3, 11, 17, 19, 13} : Finset ℕ)) ×ˢ (({3, 11, 17, 19, 13} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 17), (3, 19), (3, 13), (11, 17), (11, 19), (11, 13), (17, 19), (13, 17), (13, 19)} from by decide]
        norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
      have hBE : w20Fprod (w8Cofactor D 23).primeFactors (w20Kappa 23 ({13} : Finset ℕ)) - w20Cross2 (w8Cofactor D 23).primeFactors 23 ≤ ((7430 : ℚ) / 4199) := by
        rw [hsuppE, hFE, hXE]; norm_num
      have hsumE := w19_sum_ge_of_threshold (D := w8Cofactor D 23) (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) (by norm_num) htE (w19_kappa_hyp_gen (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) hCEfacts) hBE
      have hcertE : (2 - ((161280 : ℚ) / 81719)) + (51 : ℚ) / (9561123 : ℚ) ≤ 23 * (((6720 : ℚ) / 3553) - ((7430 : ℚ) / 4199)) := by norm_num
      have hPsiN := w19_excess_bmid hexc ht hsumE hcertE (by norm_num) hDminN (by omega)
      exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 29
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((4492800 : ℚ) / 2369851) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({3, 11, 17, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((4492800 : ℚ) / 2369851) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 21328659 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({3, 11, 17, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({3, 11, 17, 19, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({3, 11, 17, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p) = 21328659 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 10092 ≤ D := by
        have hED0 : w8Cofactor D 29 * 29 ^ D.factorization 29 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 29)
        have hres0 : 12 * 29 ≤ w8Cofactor D 29 :=
          hres 29 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 29 ^ 1 ≤ 29 ^ D.factorization 29 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 29 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 29) * 29 ^ 1 ≤ w8Cofactor D 29 * 29 ^ D.factorization 29 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 10092 = (12 * 29) * 29 ^ 1 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 29 * 29 ≤ D := by
        have hresq : 12 * 29 ≤ D' := by
          have h1 := hres 29 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 29 * 29 = 29 * (12 * 29) := by ring
          _ ≤ 29 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({29} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hD'ltMc : D' < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := by
      have h1 : 29 * D' < 29 * (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) := by
        rw [← hDeq, Nat.mul_comm 29 (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e)]
        exact hDlt
      exact (Nat.mul_lt_mul_left (by norm_num)).mp h1
    obtain ⟨p, hpPV, hplt⟩ := w19_exists_lt_of_lt hD'dvdMc (by positivity) hD'0 (w19_supp_tupleB ha3 hb1 hc1 hd1 he1) hSeq hD'ltMc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
    rcases hpPV with rfl | rfl | rfl | rfl | rfl
    · -- p* = 3
      have hltps : D.factorization 3 < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29).factorization 3 := by
        have hqf : (29).factorization 3 = 0 := by
          rw [(by norm_num : Nat.Prime 29).factorization, Finsupp.single_apply, if_neg (by norm_num : ¬ (29 : ℕ) = 3)]
        have e2 : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29).factorization 3 = (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization 3 := by
          rw [Nat.factorization_mul (by positivity) (by norm_num), Finsupp.add_apply, hqf, add_zero]
        rw [hexpD 3 (haqD 3 (by decide)), e2]
        exact hplt
      have hexc := w19_excess_at_of_lt (p := 3) (by norm_num) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hltps
      have hsuppE : (w8Cofactor D 3).primeFactors = ({11, 17, 19, 23, 29} : Finset ℕ) := by
        rw [w20_supp_cofactor (by norm_num) (by omega), hsuppD0]
        decide
      have htE : ((3110400 : ℚ) / 2369851) ≤ I (w8Cofactor D 3) := by
        have hLvE : ∀ p ∈ (w8Cofactor D 3).primeFactors, (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p ≤ (w8Cofactor D 3).factorization p := by
          intro p hp
          rw [hsuppE] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show 1 ≤ (w8Cofactor D 3).factorization 11
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (11 : ℕ) ≠ 3)]
            exact hLv 11 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 3).factorization 17
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (17 : ℕ) ≠ 3)]
            exact hLv 17 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 3).factorization 19
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (19 : ℕ) ≠ 3)]
            exact hLv 19 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 3).factorization 23
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (23 : ℕ) ≠ 3)]
            exact hLv 23 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 3).factorization 29
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (29 : ℕ) ≠ 3)]
            exact hLv 29 (by rw [hsuppD0]; decide)
        have hprod := w20_prod_f_le_I (D := w8Cofactor D 3) (w19_cofactor_ne (by norm_num) (by omega)) (L := fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) hLvE
        rw [hsuppE] at hprod
        have heval : (∏ p ∈ ({11, 17, 19, 23, 29} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((3110400 : ℚ) / 2369851) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hCEfacts : ∀ p ∈ ({29} : Finset ℕ), (w8Cofactor D 3).factorization p ≤ 1 := by
        intro p hp
        fin_cases hp
        · rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (29 : ℕ) ≠ 3)]
          omega
      have hFE : w20Fprod ({11, 17, 19, 23, 29} : Finset ℕ) (w20Kappa 3 ({29} : Finset ℕ)) = (1 : ℚ) := by
        norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
      have hXE : w20Cross2 ({11, 17, 19, 23, 29} : Finset ℕ) 3 = (0 : ℚ) := by
        unfold w20Cross2
        rw [show ((({11, 17, 19, 23, 29} : Finset ℕ)) ×ˢ (({11, 17, 19, 23, 29} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
        norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
      have hBE : w20Fprod (w8Cofactor D 3).primeFactors (w20Kappa 3 ({29} : Finset ℕ)) - w20Cross2 (w8Cofactor D 3).primeFactors 3 ≤ (1 : ℚ) := by
        rw [hsuppE, hFE, hXE]; norm_num
      have hsumE := w19_sum_ge_of_threshold (D := w8Cofactor D 3) (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) (by norm_num) htE (w19_kappa_hyp_gen (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) hCEfacts) hBE
      have hcertE : (2 - ((4492800 : ℚ) / 2369851)) + (51 : ℚ) / (21328659 : ℚ) ≤ 3 * (((3110400 : ℚ) / 2369851) - (1 : ℚ)) := by norm_num
      have hPsiN := w19_excess_bmid hexc ht hsumE hcertE (by norm_num) hDminN (by omega)
      exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
    · -- p* = 11
      have hltps : D.factorization 11 < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29).factorization 11 := by
        have hqf : (29).factorization 11 = 0 := by
          rw [(by norm_num : Nat.Prime 29).factorization, Finsupp.single_apply, if_neg (by norm_num : ¬ (29 : ℕ) = 11)]
        have e2 : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29).factorization 11 = (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization 11 := by
          rw [Nat.factorization_mul (by positivity) (by norm_num), Finsupp.add_apply, hqf, add_zero]
        rw [hexpD 11 (haqD 11 (by decide)), e2]
        exact hplt
      have hexc := w19_excess_at_of_lt (p := 11) (by norm_num) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hltps
      have hsuppE : (w8Cofactor D 11).primeFactors = ({3, 17, 19, 23, 29} : Finset ℕ) := by
        rw [w20_supp_cofactor (by norm_num) (by omega), hsuppD0]
        decide
      have htE : ((374400 : ℚ) / 215441) ≤ I (w8Cofactor D 11) := by
        have hLvE : ∀ p ∈ (w8Cofactor D 11).primeFactors, (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p ≤ (w8Cofactor D 11).factorization p := by
          intro p hp
          rw [hsuppE] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show 2 ≤ (w8Cofactor D 11).factorization 3
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (3 : ℕ) ≠ 11)]
            exact hLv 3 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 11).factorization 17
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (17 : ℕ) ≠ 11)]
            exact hLv 17 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 11).factorization 19
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (19 : ℕ) ≠ 11)]
            exact hLv 19 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 11).factorization 23
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (23 : ℕ) ≠ 11)]
            exact hLv 23 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 11).factorization 29
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (29 : ℕ) ≠ 11)]
            exact hLv 29 (by rw [hsuppD0]; decide)
        have hprod := w20_prod_f_le_I (D := w8Cofactor D 11) (w19_cofactor_ne (by norm_num) (by omega)) (L := fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) hLvE
        rw [hsuppE] at hprod
        have heval : (∏ p ∈ ({3, 17, 19, 23, 29} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((374400 : ℚ) / 215441) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hCEfacts : ∀ p ∈ ({29} : Finset ℕ), (w8Cofactor D 11).factorization p ≤ 1 := by
        intro p hp
        fin_cases hp
        · rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (29 : ℕ) ≠ 11)]
          omega
      have hFE : w20Fprod ({3, 17, 19, 23, 29} : Finset ℕ) (w20Kappa 11 ({29} : Finset ℕ)) = ((13 : ℚ) / 9) := by
        norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
      have hXE : w20Cross2 ({3, 17, 19, 23, 29} : Finset ℕ) 11 = (0 : ℚ) := by
        unfold w20Cross2
        rw [show ((({3, 17, 19, 23, 29} : Finset ℕ)) ×ˢ (({3, 17, 19, 23, 29} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
        norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
      have hBE : w20Fprod (w8Cofactor D 11).primeFactors (w20Kappa 11 ({29} : Finset ℕ)) - w20Cross2 (w8Cofactor D 11).primeFactors 11 ≤ ((13 : ℚ) / 9) := by
        rw [hsuppE, hFE, hXE]; norm_num
      have hsumE := w19_sum_ge_of_threshold (D := w8Cofactor D 11) (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) (by norm_num) htE (w19_kappa_hyp_gen (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) hCEfacts) hBE
      have hcertE : (2 - ((4492800 : ℚ) / 2369851)) + (51 : ℚ) / (21328659 : ℚ) ≤ 11 * (((374400 : ℚ) / 215441) - ((13 : ℚ) / 9)) := by norm_num
      have hPsiN := w19_excess_bmid hexc ht hsumE hcertE (by norm_num) hDminN (by omega)
      exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
    · -- p* = 17
      have hltps : D.factorization 17 < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29).factorization 17 := by
        have hqf : (29).factorization 17 = 0 := by
          rw [(by norm_num : Nat.Prime 29).factorization, Finsupp.single_apply, if_neg (by norm_num : ¬ (29 : ℕ) = 17)]
        have e2 : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29).factorization 17 = (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization 17 := by
          rw [Nat.factorization_mul (by positivity) (by norm_num), Finsupp.add_apply, hqf, add_zero]
        rw [hexpD 17 (haqD 17 (by decide)), e2]
        exact hplt
      have hexc := w19_excess_at_of_lt (p := 17) (by norm_num) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hltps
      have hsuppE : (w8Cofactor D 17).primeFactors = ({3, 11, 19, 23, 29} : Finset ℕ) := by
        rw [w20_supp_cofactor (by norm_num) (by omega), hsuppD0]
        decide
      have htE : ((249600 : ℚ) / 139403) ≤ I (w8Cofactor D 17) := by
        have hLvE : ∀ p ∈ (w8Cofactor D 17).primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p ≤ (w8Cofactor D 17).factorization p := by
          intro p hp
          rw [hsuppE] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show 2 ≤ (w8Cofactor D 17).factorization 3
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (3 : ℕ) ≠ 17)]
            exact hLv 3 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 17).factorization 11
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (11 : ℕ) ≠ 17)]
            exact hLv 11 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 17).factorization 19
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (19 : ℕ) ≠ 17)]
            exact hLv 19 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 17).factorization 23
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (23 : ℕ) ≠ 17)]
            exact hLv 23 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 17).factorization 29
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (29 : ℕ) ≠ 17)]
            exact hLv 29 (by rw [hsuppD0]; decide)
        have hprod := w20_prod_f_le_I (D := w8Cofactor D 17) (w19_cofactor_ne (by norm_num) (by omega)) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) hLvE
        rw [hsuppE] at hprod
        have heval : (∏ p ∈ ({3, 11, 19, 23, 29} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((249600 : ℚ) / 139403) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hCEfacts : ∀ p ∈ ({29} : Finset ℕ), (w8Cofactor D 17).factorization p ≤ 1 := by
        intro p hp
        fin_cases hp
        · rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (29 : ℕ) ≠ 17)]
          omega
      have hFE : w20Fprod ({3, 11, 19, 23, 29} : Finset ℕ) (w20Kappa 17 ({29} : Finset ℕ)) = ((52 : ℚ) / 33) := by
        norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
      have hXE : w20Cross2 ({3, 11, 19, 23, 29} : Finset ℕ) 17 = ((1 : ℚ) / 33) := by
        unfold w20Cross2
        rw [show ((({3, 11, 19, 23, 29} : Finset ℕ)) ×ˢ (({3, 11, 19, 23, 29} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
        norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
      have hBE : w20Fprod (w8Cofactor D 17).primeFactors (w20Kappa 17 ({29} : Finset ℕ)) - w20Cross2 (w8Cofactor D 17).primeFactors 17 ≤ ((17 : ℚ) / 11) := by
        rw [hsuppE, hFE, hXE]; norm_num
      have hsumE := w19_sum_ge_of_threshold (D := w8Cofactor D 17) (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) (by norm_num) htE (w19_kappa_hyp_gen (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) hCEfacts) hBE
      have hcertE : (2 - ((4492800 : ℚ) / 2369851)) + (51 : ℚ) / (21328659 : ℚ) ≤ 17 * (((249600 : ℚ) / 139403) - ((17 : ℚ) / 11)) := by norm_num
      have hPsiN := w19_excess_bmid hexc ht hsumE hcertE (by norm_num) hDminN (by omega)
      exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
    · -- p* = 19
      have hltps : D.factorization 19 < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29).factorization 19 := by
        have hqf : (29).factorization 19 = 0 := by
          rw [(by norm_num : Nat.Prime 29).factorization, Finsupp.single_apply, if_neg (by norm_num : ¬ (29 : ℕ) = 19)]
        have e2 : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29).factorization 19 = (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization 19 := by
          rw [Nat.factorization_mul (by positivity) (by norm_num), Finsupp.add_apply, hqf, add_zero]
        rw [hexpD 19 (haqD 19 (by decide)), e2]
        exact hplt
      have hexc := w19_excess_at_of_lt (p := 19) (by norm_num) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hltps
      have hsuppE : (w8Cofactor D 19).primeFactors = ({3, 11, 17, 23, 29} : Finset ℕ) := by
        rw [w20_supp_cofactor (by norm_num) (by omega), hsuppD0]
        decide
      have htE : ((224640 : ℚ) / 124729) ≤ I (w8Cofactor D 19) := by
        have hLvE : ∀ p ∈ (w8Cofactor D 19).primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p ≤ (w8Cofactor D 19).factorization p := by
          intro p hp
          rw [hsuppE] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show 2 ≤ (w8Cofactor D 19).factorization 3
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (3 : ℕ) ≠ 19)]
            exact hLv 3 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 19).factorization 11
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (11 : ℕ) ≠ 19)]
            exact hLv 11 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 19).factorization 17
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (17 : ℕ) ≠ 19)]
            exact hLv 17 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 19).factorization 23
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (23 : ℕ) ≠ 19)]
            exact hLv 23 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 19).factorization 29
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (29 : ℕ) ≠ 19)]
            exact hLv 29 (by rw [hsuppD0]; decide)
        have hprod := w20_prod_f_le_I (D := w8Cofactor D 19) (w19_cofactor_ne (by norm_num) (by omega)) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) hLvE
        rw [hsuppE] at hprod
        have heval : (∏ p ∈ ({3, 11, 17, 23, 29} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((224640 : ℚ) / 124729) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hCEfacts : ∀ p ∈ ({29} : Finset ℕ), (w8Cofactor D 19).factorization p ≤ 1 := by
        intro p hp
        fin_cases hp
        · rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (29 : ℕ) ≠ 19)]
          omega
      have hFE : w20Fprod ({3, 11, 17, 23, 29} : Finset ℕ) (w20Kappa 19 ({29} : Finset ℕ)) = ((312 : ℚ) / 187) := by
        norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
      have hXE : w20Cross2 ({3, 11, 17, 23, 29} : Finset ℕ) 19 = ((31 : ℚ) / 561) := by
        unfold w20Cross2
        rw [show ((({3, 11, 17, 23, 29} : Finset ℕ)) ×ˢ (({3, 11, 17, 23, 29} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 17), (11, 17)} from by decide]
        norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
      have hBE : w20Fprod (w8Cofactor D 19).primeFactors (w20Kappa 19 ({29} : Finset ℕ)) - w20Cross2 (w8Cofactor D 19).primeFactors 19 ≤ ((905 : ℚ) / 561) := by
        rw [hsuppE, hFE, hXE]; norm_num
      have hsumE := w19_sum_ge_of_threshold (D := w8Cofactor D 19) (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) (by norm_num) htE (w19_kappa_hyp_gen (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) hCEfacts) hBE
      have hcertE : (2 - ((4492800 : ℚ) / 2369851)) + (51 : ℚ) / (21328659 : ℚ) ≤ 19 * (((224640 : ℚ) / 124729) - ((905 : ℚ) / 561)) := by norm_num
      have hPsiN := w19_excess_bmid hexc ht hsumE hcertE (by norm_num) hDminN (by omega)
      exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
    · -- p* = 23
      have hltps : D.factorization 23 < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29).factorization 23 := by
        have hqf : (29).factorization 23 = 0 := by
          rw [(by norm_num : Nat.Prime 29).factorization, Finsupp.single_apply, if_neg (by norm_num : ¬ (29 : ℕ) = 23)]
        have e2 : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29).factorization 23 = (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization 23 := by
          rw [Nat.factorization_mul (by positivity) (by norm_num), Finsupp.add_apply, hqf, add_zero]
        rw [hexpD 23 (haqD 23 (by decide)), e2]
        exact hplt
      have hexc := w19_excess_at_of_lt (p := 23) (by norm_num) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hltps
      have hsuppE : (w8Cofactor D 23).primeFactors = ({3, 11, 17, 19, 29} : Finset ℕ) := by
        rw [w20_supp_cofactor (by norm_num) (by omega), hsuppD0]
        decide
      have htE : ((187200 : ℚ) / 103037) ≤ I (w8Cofactor D 23) := by
        have hLvE : ∀ p ∈ (w8Cofactor D 23).primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) p ≤ (w8Cofactor D 23).factorization p := by
          intro p hp
          rw [hsuppE] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · show 2 ≤ (w8Cofactor D 23).factorization 3
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (3 : ℕ) ≠ 23)]
            exact hLv 3 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 23).factorization 11
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (11 : ℕ) ≠ 23)]
            exact hLv 11 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 23).factorization 17
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (17 : ℕ) ≠ 23)]
            exact hLv 17 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 23).factorization 19
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (19 : ℕ) ≠ 23)]
            exact hLv 19 (by rw [hsuppD0]; decide)
          · show 1 ≤ (w8Cofactor D 23).factorization 29
            rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (29 : ℕ) ≠ 23)]
            exact hLv 29 (by rw [hsuppD0]; decide)
        have hprod := w20_prod_f_le_I (D := w8Cofactor D 23) (w19_cofactor_ne (by norm_num) (by omega)) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) hLvE
        rw [hsuppE] at hprod
        have heval : (∏ p ∈ ({3, 11, 17, 19, 29} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((187200 : ℚ) / 103037) := by
          norm_num [Finset.prod_insert, Finset.sum_range_succ]
        exact le_trans (le_of_eq heval.symm) hprod
      have hCEfacts : ∀ p ∈ ({29} : Finset ℕ), (w8Cofactor D 23).factorization p ≤ 1 := by
        intro p hp
        fin_cases hp
        · rw [w20_exp_cofactor_ne (by norm_num) (by omega) (by norm_num : (29 : ℕ) ≠ 23)]
          omega
      have hFE : w20Fprod ({3, 11, 17, 19, 29} : Finset ℕ) (w20Kappa 23 ({29} : Finset ℕ)) = ((6240 : ℚ) / 3553) := by
        norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
      have hXE : w20Cross2 ({3, 11, 17, 19, 29} : Finset ℕ) 23 = ((860 : ℚ) / 10659) := by
        unfold w20Cross2
        rw [show ((({3, 11, 17, 19, 29} : Finset ℕ)) ×ˢ (({3, 11, 17, 19, 29} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 17), (3, 19), (11, 17), (11, 19), (17, 19)} from by decide]
        norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
      have hBE : w20Fprod (w8Cofactor D 23).primeFactors (w20Kappa 23 ({29} : Finset ℕ)) - w20Cross2 (w8Cofactor D 23).primeFactors 23 ≤ ((940 : ℚ) / 561) := by
        rw [hsuppE, hFE, hXE]; norm_num
      have hsumE := w19_sum_ge_of_threshold (D := w8Cofactor D 23) (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) (by norm_num) htE (w19_kappa_hyp_gen (Nat.pos_of_ne_zero (w19_cofactor_ne (by norm_num) (by omega))) hCEfacts) hBE
      have hcertE : (2 - ((4492800 : ℚ) / 2369851)) + (51 : ℚ) / (21328659 : ℚ) ≤ 23 * (((187200 : ℚ) / 103037) - ((940 : ℚ) / 561)) := by norm_num
      have hPsiN := w19_excess_bmid hexc ht hsumE hcertE (by norm_num) hDminN (by omega)
      exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_1_b1 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({3, 11, 17, 19} : Finset ℕ)) (hb3 : D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hqD' : ¬ q ∣ D' := fun h => hqM (dvd_trans h hD'dvdMc)
  have hvq1 : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
    intro s hs
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 11, 17, 19} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqPV : q ∉ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsB] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hcofDq : w8Cofactor D q = D' := by
    unfold w8Cofactor
    rw [hvq1, pow_one, hDeq]
    exact Nat.mul_div_cancel_left D' hq.pos
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 5
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((6912 : ℚ) / 3553) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({3, 11, 17, 19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((6912 : ℚ) / 3553) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 53295 ≤ D := by
      have hprodle : (∏ p ∈ (insert 5 ({3, 11, 17, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 5 ({3, 11, 17, 19} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 5 ({3, 11, 17, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) = 53295 := by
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
      have h12q : 12 * 5 * 5 ≤ D := by
        have hresq : 12 * 5 ≤ D' := by
          have h1 := hres 5 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 5 * 5 = 5 * (12 * 5) := by ring
          _ ≤ 5 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({3, 5} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
      · omega
    have hmissD' : ∀ r ∈ ({23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 5)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({23} : Finset ℕ) ⊆ (∏ r ∈ ({23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({23} : Finset ℕ), r) = 23 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 5 ({3, 11, 17, 19} : Finset ℕ)) (w20Kappa 23 ({3, 5} : Finset ℕ)) = ((6912 : ℚ) / 3553) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 5 ({3, 11, 17, 19} : Finset ℕ)) 23 = ((587 : ℚ) / 4845) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3, 11, 17, 19} : Finset ℕ))) ×ˢ ((insert 5 ({3, 11, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 17), (3, 19), (11, 17), (11, 19), (17, 19), (5, 11), (5, 17), (5, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((6912 : ℚ) / 3553)) + (51 : ℚ) / (53295 : ℚ) ≤
        ∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((6912 : ℚ) / 3553) - (w20Fprod (insert 5 ({3, 11, 17, 19} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)) - w20Cross2 (insert 5 ({3, 11, 17, 19} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (C := ({3, 5} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 5 ({3, 11, 17, 19} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)) - w20Cross2 (insert 5 ({3, 11, 17, 19} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 7
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((46080 : ℚ) / 24871) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 7 ({3, 11, 17, 19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((46080 : ℚ) / 24871) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 74613 ≤ D := by
      have hprodle : (∏ p ∈ (insert 7 ({3, 11, 17, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 7 ({3, 11, 17, 19} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 7 ({3, 11, 17, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) = 74613 := by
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
      have h12q : 12 * 7 * 7 ≤ D := by
        have hresq : 12 * 7 ≤ D' := by
          have h1 := hres 7 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 7 * 7 = 7 * (12 * 7) := by ring
          _ ≤ 7 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({3, 7} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
      · omega
    have hmissD' : ∀ r ∈ ({23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 7)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({23} : Finset ℕ) ⊆ (∏ r ∈ ({23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({23} : Finset ℕ), r) = 23 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 7 ({3, 11, 17, 19} : Finset ℕ)) (w20Kappa 23 ({3, 7} : Finset ℕ)) = ((46080 : ℚ) / 24871) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 7 ({3, 11, 17, 19} : Finset ℕ)) 23 = ((481 : ℚ) / 4389) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 11, 17, 19} : Finset ℕ))) ×ˢ ((insert 7 ({3, 11, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 17), (3, 19), (11, 17), (11, 19), (17, 19), (7, 11), (7, 17), (7, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((46080 : ℚ) / 24871)) + (51 : ℚ) / (74613 : ℚ) ≤
        ∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((46080 : ℚ) / 24871) - (w20Fprod (insert 7 ({3, 11, 17, 19} : Finset ℕ)) (w20Kappa s ({3, 7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 11, 17, 19} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (C := ({3, 7} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 7 ({3, 11, 17, 19} : Finset ℕ)) (w20Kappa s ({3, 7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 11, 17, 19} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 13
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((80640 : ℚ) / 46189) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 13 ({3, 11, 17, 19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((80640 : ℚ) / 46189) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 138567 ≤ D := by
      have hprodle : (∏ p ∈ (insert 13 ({3, 11, 17, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 13 ({3, 11, 17, 19} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 13 ({3, 11, 17, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) = 138567 := by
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
      have h12q : 12 * 13 * 13 ≤ D := by
        have hresq : 12 * 13 ≤ D' := by
          have h1 := hres 13 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 13 * 13 = 13 * (12 * 13) := by ring
          _ ≤ 13 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({3, 13} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
      · omega
    have hmissD' : ∀ r ∈ ({23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 13)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({23} : Finset ℕ) ⊆ (∏ r ∈ ({23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({23} : Finset ℕ), r) = 23 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 13 ({3, 11, 17, 19} : Finset ℕ)) (w20Kappa 23 ({3, 13} : Finset ℕ)) = ((80640 : ℚ) / 46189) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 13 ({3, 11, 17, 19} : Finset ℕ)) 23 = ((5630 : ℚ) / 46189) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 11, 17, 19} : Finset ℕ))) ×ˢ ((insert 13 ({3, 11, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 17), (3, 19), (3, 13), (11, 17), (11, 19), (11, 13), (17, 19), (13, 17), (13, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((80640 : ℚ) / 46189)) + (51 : ℚ) / (138567 : ℚ) ≤
        ∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((80640 : ℚ) / 46189) - (w20Fprod (insert 13 ({3, 11, 17, 19} : Finset ℕ)) (w20Kappa s ({3, 13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 11, 17, 19} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (C := ({3, 13} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 13 ({3, 11, 17, 19} : Finset ℕ)) (w20Kappa s ({3, 13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 11, 17, 19} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 29
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((172800 : ℚ) / 103037) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({3, 11, 17, 19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((172800 : ℚ) / 103037) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 309111 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({3, 11, 17, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({3, 11, 17, 19} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({3, 11, 17, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) p) = 309111 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 10092 ≤ D := by
        have hED0 : w8Cofactor D 29 * 29 ^ D.factorization 29 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 29)
        have hres0 : 12 * 29 ≤ w8Cofactor D 29 :=
          hres 29 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 29 ^ 1 ≤ 29 ^ D.factorization 29 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 29 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 29) * 29 ^ 1 ≤ w8Cofactor D 29 * 29 ^ D.factorization 29 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 10092 = (12 * 29) * 29 ^ 1 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 29 * 29 ≤ D := by
        have hresq : 12 * 29 ≤ D' := by
          have h1 := hres 29 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 29 * 29 = 29 * (12 * 29) := by ring
          _ ≤ 29 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({3, 29} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
      · omega
    have hmissD' : ∀ r ∈ ({23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({23} : Finset ℕ) ⊆ (∏ r ∈ ({23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({23} : Finset ℕ), r) = 23 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({3, 11, 17, 19} : Finset ℕ)) (w20Kappa 23 ({3, 29} : Finset ℕ)) = ((5760 : ℚ) / 3553) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({3, 11, 17, 19} : Finset ℕ)) 23 = ((860 : ℚ) / 10659) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 11, 17, 19} : Finset ℕ))) ×ˢ ((insert 29 ({3, 11, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 17), (3, 19), (11, 17), (11, 19), (17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((172800 : ℚ) / 103037)) + (51 : ℚ) / (309111 : ℚ) ≤
        ∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((172800 : ℚ) / 103037) - (w20Fprod (insert 29 ({3, 11, 17, 19} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 11, 17, 19} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (C := ({3, 29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({3, 11, 17, 19} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 11, 17, 19} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_1_b2 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({3, 11, 17, 19} : Finset ℕ)) (hb3 : ¬ D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hqD' : ¬ q ∣ D' := fun h => hqM (dvd_trans h hD'dvdMc)
  have hvq1 : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
    intro s hs
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 11, 17, 19} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqPV : q ∉ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsB] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hcofDq : w8Cofactor D q = D' := by
    unfold w8Cofactor
    rw [hvq1, pow_one, hDeq]
    exact Nat.mul_div_cancel_left D' hq.pos
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 5
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((7488 : ℚ) / 3553) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({3, 11, 17, 19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((7488 : ℚ) / 3553) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    exfalso
    have hIlt : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 (by omega)
    linarith [ht, hIlt]
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 7
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((49920 : ℚ) / 24871) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 7 ({3, 11, 17, 19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((49920 : ℚ) / 24871) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    exfalso
    have hIlt : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 (by omega)
    linarith [ht, hIlt]
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 13
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((6720 : ℚ) / 3553) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 13 ({3, 11, 17, 19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((6720 : ℚ) / 3553) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 415701 ≤ D := by
      have hprodle : (∏ p ∈ (insert 13 ({3, 11, 17, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 13 ({3, 11, 17, 19} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 13 ({3, 11, 17, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) = 415701 := by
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
      have h12q : 12 * 13 * 13 ≤ D := by
        have hresq : 12 * 13 ≤ D' := by
          have h1 := hres 13 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 13 * 13 = 13 * (12 * 13) := by ring
          _ ≤ 13 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({13} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 13)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({23} : Finset ℕ) ⊆ (∏ r ∈ ({23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({23} : Finset ℕ), r) = 23 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 13 ({3, 11, 17, 19} : Finset ℕ)) (w20Kappa 23 ({13} : Finset ℕ)) = ((6720 : ℚ) / 3553) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 13 ({3, 11, 17, 19} : Finset ℕ)) 23 = ((5630 : ℚ) / 46189) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 11, 17, 19} : Finset ℕ))) ×ˢ ((insert 13 ({3, 11, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 17), (3, 19), (3, 13), (11, 17), (11, 19), (11, 13), (17, 19), (13, 17), (13, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((6720 : ℚ) / 3553)) + (51 : ℚ) / (415701 : ℚ) ≤
        ∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((6720 : ℚ) / 3553) - (w20Fprod (insert 13 ({3, 11, 17, 19} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 11, 17, 19} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (C := ({13} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 13 ({3, 11, 17, 19} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 11, 17, 19} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 29
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((187200 : ℚ) / 103037) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({3, 11, 17, 19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((187200 : ℚ) / 103037) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 927333 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({3, 11, 17, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({3, 11, 17, 19} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({3, 11, 17, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) p) = 927333 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 10092 ≤ D := by
        have hED0 : w8Cofactor D 29 * 29 ^ D.factorization 29 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 29)
        have hres0 : 12 * 29 ≤ w8Cofactor D 29 :=
          hres 29 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 29 ^ 1 ≤ 29 ^ D.factorization 29 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 29 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 29) * 29 ^ 1 ≤ w8Cofactor D 29 * 29 ^ D.factorization 29 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 10092 = (12 * 29) * 29 ^ 1 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 29 * 29 ≤ D := by
        have hresq : 12 * 29 ≤ D' := by
          have h1 := hres 29 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 29 * 29 = 29 * (12 * 29) := by ring
          _ ≤ 29 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({29} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({23} : Finset ℕ) ⊆ (∏ r ∈ ({23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({23} : Finset ℕ), r) = 23 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({3, 11, 17, 19} : Finset ℕ)) (w20Kappa 23 ({29} : Finset ℕ)) = ((6240 : ℚ) / 3553) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({3, 11, 17, 19} : Finset ℕ)) 23 = ((860 : ℚ) / 10659) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 11, 17, 19} : Finset ℕ))) ×ˢ ((insert 29 ({3, 11, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 17), (3, 19), (11, 17), (11, 19), (17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((187200 : ℚ) / 103037)) + (51 : ℚ) / (927333 : ℚ) ≤
        ∑ s ∈ ({23} : Finset ℕ), (s : ℚ) * (((187200 : ℚ) / 103037) - (w20Fprod (insert 29 ({3, 11, 17, 19} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 11, 17, 19} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (C := ({29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({3, 11, 17, 19} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 11, 17, 19} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_2_b1 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({3, 11, 17, 23} : Finset ℕ)) (hb3 : D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hqD' : ¬ q ∣ D' := fun h => hqM (dvd_trans h hD'dvdMc)
  have hvq1 : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
    intro s hs
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 11, 17, 23} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqPV : q ∉ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsB] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hcofDq : w8Cofactor D q = D' := by
    unfold w8Cofactor
    rw [hvq1, pow_one, hDeq]
    exact Nat.mul_div_cancel_left D' hq.pos
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 5
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((41472 : ℚ) / 21505) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({3, 11, 17, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((41472 : ℚ) / 21505) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 64515 ≤ D := by
      have hprodle : (∏ p ∈ (insert 5 ({3, 11, 17, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 5 ({3, 11, 17, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 5 ({3, 11, 17, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) = 64515 := by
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
      have h12q : 12 * 5 * 5 ≤ D := by
        have hresq : 12 * 5 ≤ D' := by
          have h1 := hres 5 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 5 * 5 = 5 * (12 * 5) := by ring
          _ ≤ 5 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({3, 5} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
      · omega
    have hmissD' : ∀ r ∈ ({19} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({19} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 5)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({19} : Finset ℕ) ⊆ (∏ r ∈ ({19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({19} : Finset ℕ), r) = 19 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 5 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa 19 ({3, 5} : Finset ℕ)) = ((1728 : ℚ) / 935) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 5 ({3, 11, 17, 23} : Finset ℕ)) 19 = ((239 : ℚ) / 2805) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3, 11, 17, 23} : Finset ℕ))) ×ˢ ((insert 5 ({3, 11, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 17), (11, 17), (5, 11), (5, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((41472 : ℚ) / 21505)) + (51 : ℚ) / (64515 : ℚ) ≤
        ∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((41472 : ℚ) / 21505) - (w20Fprod (insert 5 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)) - w20Cross2 (insert 5 ({3, 11, 17, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (C := ({3, 5} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 5 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)) - w20Cross2 (insert 5 ({3, 11, 17, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 7
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((55296 : ℚ) / 30107) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 7 ({3, 11, 17, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((55296 : ℚ) / 30107) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 90321 ≤ D := by
      have hprodle : (∏ p ∈ (insert 7 ({3, 11, 17, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 7 ({3, 11, 17, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 7 ({3, 11, 17, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) = 90321 := by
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
      have h12q : 12 * 7 * 7 ≤ D := by
        have hresq : 12 * 7 ≤ D' := by
          have h1 := hres 7 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 7 * 7 = 7 * (12 * 7) := by ring
          _ ≤ 7 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({3, 7} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
      · omega
    have hmissD' : ∀ r ∈ ({19} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({19} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 7)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({19} : Finset ℕ) ⊆ (∏ r ∈ ({19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({19} : Finset ℕ), r) = 19 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 7 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa 19 ({3, 7} : Finset ℕ)) = ((2304 : ℚ) / 1309) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 7 ({3, 11, 17, 23} : Finset ℕ)) 19 = ((488 : ℚ) / 3927) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 11, 17, 23} : Finset ℕ))) ×ˢ ((insert 7 ({3, 11, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 17), (3, 7), (11, 17), (7, 11), (7, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((55296 : ℚ) / 30107)) + (51 : ℚ) / (90321 : ℚ) ≤
        ∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((55296 : ℚ) / 30107) - (w20Fprod (insert 7 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa s ({3, 7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 11, 17, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (C := ({3, 7} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 7 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa s ({3, 7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 11, 17, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 13
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((96768 : ℚ) / 55913) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 13 ({3, 11, 17, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((96768 : ℚ) / 55913) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 167739 ≤ D := by
      have hprodle : (∏ p ∈ (insert 13 ({3, 11, 17, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 13 ({3, 11, 17, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 13 ({3, 11, 17, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) = 167739 := by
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
      have h12q : 12 * 13 * 13 ≤ D := by
        have hresq : 12 * 13 ≤ D' := by
          have h1 := hres 13 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 13 * 13 = 13 * (12 * 13) := by ring
          _ ≤ 13 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({3, 13} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
      · omega
    have hmissD' : ∀ r ∈ ({19} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({19} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 13)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({19} : Finset ℕ) ⊆ (∏ r ∈ ({19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({19} : Finset ℕ), r) = 19 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 13 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa 19 ({3, 13} : Finset ℕ)) = ((4032 : ℚ) / 2431) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 13 ({3, 11, 17, 23} : Finset ℕ)) 19 = ((674 : ℚ) / 7293) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 11, 17, 23} : Finset ℕ))) ×ˢ ((insert 13 ({3, 11, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 17), (3, 13), (11, 17), (11, 13), (13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((96768 : ℚ) / 55913)) + (51 : ℚ) / (167739 : ℚ) ≤
        ∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((96768 : ℚ) / 55913) - (w20Fprod (insert 13 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa s ({3, 13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 11, 17, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (C := ({3, 13} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 13 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa s ({3, 13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 11, 17, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 29
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((207360 : ℚ) / 124729) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({3, 11, 17, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((207360 : ℚ) / 124729) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 374187 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({3, 11, 17, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({3, 11, 17, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({3, 11, 17, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p) = 374187 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 10092 ≤ D := by
        have hED0 : w8Cofactor D 29 * 29 ^ D.factorization 29 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 29)
        have hres0 : 12 * 29 ≤ w8Cofactor D 29 :=
          hres 29 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 29 ^ 1 ≤ 29 ^ D.factorization 29 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 29 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 29) * 29 ^ 1 ≤ w8Cofactor D 29 * 29 ^ D.factorization 29 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 10092 = (12 * 29) * 29 ^ 1 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 29 * 29 ≤ D := by
        have hresq : 12 * 29 ≤ D' := by
          have h1 := hres 29 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 29 * 29 = 29 * (12 * 29) := by ring
          _ ≤ 29 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({3, 29} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
      · omega
    have hmissD' : ∀ r ∈ ({19} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({19} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({19} : Finset ℕ) ⊆ (∏ r ∈ ({19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({19} : Finset ℕ), r) = 19 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa 19 ({3, 29} : Finset ℕ)) = ((288 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({3, 11, 17, 23} : Finset ℕ)) 19 = ((31 : ℚ) / 561) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 11, 17, 23} : Finset ℕ))) ×ˢ ((insert 29 ({3, 11, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 17), (11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((207360 : ℚ) / 124729)) + (51 : ℚ) / (374187 : ℚ) ≤
        ∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((207360 : ℚ) / 124729) - (w20Fprod (insert 29 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 11, 17, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (C := ({3, 29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 11, 17, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_2_b2 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({3, 11, 17, 23} : Finset ℕ)) (hb3 : ¬ D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hqD' : ¬ q ∣ D' := fun h => hqM (dvd_trans h hD'dvdMc)
  have hvq1 : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
    intro s hs
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 11, 17, 23} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqPV : q ∉ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsB] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hcofDq : w8Cofactor D q = D' := by
    unfold w8Cofactor
    rw [hvq1, pow_one, hDeq]
    exact Nat.mul_div_cancel_left D' hq.pos
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 5
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((44928 : ℚ) / 21505) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({3, 11, 17, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((44928 : ℚ) / 21505) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    exfalso
    have hIlt : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 (by omega)
    linarith [ht, hIlt]
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 7
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((59904 : ℚ) / 30107) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 7 ({3, 11, 17, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((59904 : ℚ) / 30107) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 270963 ≤ D := by
      have hprodle : (∏ p ∈ (insert 7 ({3, 11, 17, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 7 ({3, 11, 17, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 7 ({3, 11, 17, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) = 270963 := by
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
      have h12q : 12 * 7 * 7 ≤ D := by
        have hresq : 12 * 7 ≤ D' := by
          have h1 := hres 7 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 7 * 7 = 7 * (12 * 7) := by ring
          _ ≤ 7 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({7} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({19} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({19} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 7)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({19} : Finset ℕ) ⊆ (∏ r ∈ ({19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({19} : Finset ℕ), r) = 19 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 7 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa 19 ({7} : Finset ℕ)) = ((2496 : ℚ) / 1309) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 7 ({3, 11, 17, 23} : Finset ℕ)) 19 = ((488 : ℚ) / 3927) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 11, 17, 23} : Finset ℕ))) ×ˢ ((insert 7 ({3, 11, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 17), (3, 7), (11, 17), (7, 11), (7, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((59904 : ℚ) / 30107)) + (51 : ℚ) / (270963 : ℚ) ≤
        ∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((59904 : ℚ) / 30107) - (w20Fprod (insert 7 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 11, 17, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (C := ({7} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 7 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 11, 17, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 13
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((8064 : ℚ) / 4301) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 13 ({3, 11, 17, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((8064 : ℚ) / 4301) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 503217 ≤ D := by
      have hprodle : (∏ p ∈ (insert 13 ({3, 11, 17, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 13 ({3, 11, 17, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 13 ({3, 11, 17, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) = 503217 := by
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
      have h12q : 12 * 13 * 13 ≤ D := by
        have hresq : 12 * 13 ≤ D' := by
          have h1 := hres 13 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 13 * 13 = 13 * (12 * 13) := by ring
          _ ≤ 13 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({13} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({19} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({19} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 13)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({19} : Finset ℕ) ⊆ (∏ r ∈ ({19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({19} : Finset ℕ), r) = 19 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 13 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa 19 ({13} : Finset ℕ)) = ((336 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 13 ({3, 11, 17, 23} : Finset ℕ)) 19 = ((674 : ℚ) / 7293) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 11, 17, 23} : Finset ℕ))) ×ˢ ((insert 13 ({3, 11, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 17), (3, 13), (11, 17), (11, 13), (13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((8064 : ℚ) / 4301)) + (51 : ℚ) / (503217 : ℚ) ≤
        ∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((8064 : ℚ) / 4301) - (w20Fprod (insert 13 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 11, 17, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (C := ({13} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 13 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 11, 17, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 29
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((224640 : ℚ) / 124729) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({3, 11, 17, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((224640 : ℚ) / 124729) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 1122561 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({3, 11, 17, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({3, 11, 17, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({3, 11, 17, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p) = 1122561 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 10092 ≤ D := by
        have hED0 : w8Cofactor D 29 * 29 ^ D.factorization 29 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 29)
        have hres0 : 12 * 29 ≤ w8Cofactor D 29 :=
          hres 29 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 29 ^ 1 ≤ 29 ^ D.factorization 29 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 29 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 29) * 29 ^ 1 ≤ w8Cofactor D 29 * 29 ^ D.factorization 29 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 10092 = (12 * 29) * 29 ^ 1 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 29 * 29 ≤ D := by
        have hresq : 12 * 29 ≤ D' := by
          have h1 := hres 29 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 29 * 29 = 29 * (12 * 29) := by ring
          _ ≤ 29 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({29} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({19} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({19} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({19} : Finset ℕ) ⊆ (∏ r ∈ ({19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({19} : Finset ℕ), r) = 19 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa 19 ({29} : Finset ℕ)) = ((312 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({3, 11, 17, 23} : Finset ℕ)) 19 = ((31 : ℚ) / 561) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 11, 17, 23} : Finset ℕ))) ×ˢ ((insert 29 ({3, 11, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 17), (11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((224640 : ℚ) / 124729)) + (51 : ℚ) / (1122561 : ℚ) ≤
        ∑ s ∈ ({19} : Finset ℕ), (s : ℚ) * (((224640 : ℚ) / 124729) - (w20Fprod (insert 29 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 11, 17, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (C := ({29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({3, 11, 17, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 11, 17, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_3_b1 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({3, 11, 17} : Finset ℕ)) (hb3 : D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hqD' : ¬ q ∣ D' := fun h => hqM (dvd_trans h hD'dvdMc)
  have hvq1 : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
    intro s hs
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 11, 17} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqPV : q ∉ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsB] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hcofDq : w8Cofactor D q = D' := by
    unfold w8Cofactor
    rw [hvq1, pow_one, hDeq]
    exact Nat.mul_div_cancel_left D' hq.pos
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 5
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((1728 : ℚ) / 935) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({3, 11, 17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((1728 : ℚ) / 935) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 3468 ≤ D := by
      have hprodle : (∏ p ∈ (insert 5 ({3, 11, 17} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 5 ({3, 11, 17} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 5 ({3, 11, 17} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else 1) p) = 2805 := by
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
      have h12q : 12 * 5 * 5 ≤ D := by
        have hresq : 12 * 5 ≤ D' := by
          have h1 := hres 5 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 5 * 5 = 5 * (12 * 5) := by ring
          _ ≤ 5 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({3, 5} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
      · omega
    have hmissD' : ∀ r ∈ ({19, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({19, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 5)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({19, 23} : Finset ℕ) ⊆ (∏ r ∈ ({19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({19, 23} : Finset ℕ), r) = 437 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 5 ({3, 11, 17} : Finset ℕ)) (w20Kappa 19 ({3, 5} : Finset ℕ)) = ((1728 : ℚ) / 935) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 5 ({3, 11, 17} : Finset ℕ)) 19 = ((239 : ℚ) / 2805) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3, 11, 17} : Finset ℕ))) ×ˢ ((insert 5 ({3, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 17), (11, 17), (5, 11), (5, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 5 ({3, 11, 17} : Finset ℕ)) (w20Kappa 23 ({3, 5} : Finset ℕ)) = ((1728 : ℚ) / 935) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 5 ({3, 11, 17} : Finset ℕ)) 23 = ((239 : ℚ) / 2805) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3, 11, 17} : Finset ℕ))) ×ˢ ((insert 5 ({3, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 17), (11, 17), (5, 11), (5, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((1728 : ℚ) / 935)) + (51 : ℚ) / (3468 : ℚ) ≤
        ∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((1728 : ℚ) / 935) - (w20Fprod (insert 5 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)) - w20Cross2 (insert 5 ({3, 11, 17} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (C := ({3, 5} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 5 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)) - w20Cross2 (insert 5 ({3, 11, 17} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 7
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((2304 : ℚ) / 1309) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 7 ({3, 11, 17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((2304 : ℚ) / 1309) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 3927 ≤ D := by
      have hprodle : (∏ p ∈ (insert 7 ({3, 11, 17} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 7 ({3, 11, 17} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 7 ({3, 11, 17} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else 1) p) = 3927 := by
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
      have h12q : 12 * 7 * 7 ≤ D := by
        have hresq : 12 * 7 ≤ D' := by
          have h1 := hres 7 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 7 * 7 = 7 * (12 * 7) := by ring
          _ ≤ 7 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({3, 7} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
      · omega
    have hmissD' : ∀ r ∈ ({19, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({19, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 7)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({19, 23} : Finset ℕ) ⊆ (∏ r ∈ ({19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({19, 23} : Finset ℕ), r) = 437 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 7 ({3, 11, 17} : Finset ℕ)) (w20Kappa 19 ({3, 7} : Finset ℕ)) = ((2304 : ℚ) / 1309) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 7 ({3, 11, 17} : Finset ℕ)) 19 = ((488 : ℚ) / 3927) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 11, 17} : Finset ℕ))) ×ˢ ((insert 7 ({3, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 17), (3, 7), (11, 17), (7, 11), (7, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 7 ({3, 11, 17} : Finset ℕ)) (w20Kappa 23 ({3, 7} : Finset ℕ)) = ((2304 : ℚ) / 1309) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 7 ({3, 11, 17} : Finset ℕ)) 23 = ((43 : ℚ) / 561) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 11, 17} : Finset ℕ))) ×ˢ ((insert 7 ({3, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 17), (11, 17), (7, 11), (7, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((2304 : ℚ) / 1309)) + (51 : ℚ) / (3927 : ℚ) ≤
        ∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((2304 : ℚ) / 1309) - (w20Fprod (insert 7 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 11, 17} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (C := ({3, 7} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 7 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 11, 17} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 13
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((4032 : ℚ) / 2431) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 13 ({3, 11, 17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((4032 : ℚ) / 2431) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 7293 ≤ D := by
      have hprodle : (∏ p ∈ (insert 13 ({3, 11, 17} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 13 ({3, 11, 17} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 13 ({3, 11, 17} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else 1) p) = 7293 := by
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
      have h12q : 12 * 13 * 13 ≤ D := by
        have hresq : 12 * 13 ≤ D' := by
          have h1 := hres 13 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 13 * 13 = 13 * (12 * 13) := by ring
          _ ≤ 13 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({3, 13} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
      · omega
    have hmissD' : ∀ r ∈ ({19, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({19, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 13)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({19, 23} : Finset ℕ) ⊆ (∏ r ∈ ({19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({19, 23} : Finset ℕ), r) = 437 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 13 ({3, 11, 17} : Finset ℕ)) (w20Kappa 19 ({3, 13} : Finset ℕ)) = ((4032 : ℚ) / 2431) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 13 ({3, 11, 17} : Finset ℕ)) 19 = ((674 : ℚ) / 7293) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 11, 17} : Finset ℕ))) ×ˢ ((insert 13 ({3, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 17), (3, 13), (11, 17), (11, 13), (13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 13 ({3, 11, 17} : Finset ℕ)) (w20Kappa 23 ({3, 13} : Finset ℕ)) = ((4032 : ℚ) / 2431) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 13 ({3, 11, 17} : Finset ℕ)) 23 = ((674 : ℚ) / 7293) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 11, 17} : Finset ℕ))) ×ˢ ((insert 13 ({3, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 17), (3, 13), (11, 17), (11, 13), (13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((4032 : ℚ) / 2431)) + (51 : ℚ) / (7293 : ℚ) ≤
        ∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((4032 : ℚ) / 2431) - (w20Fprod (insert 13 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 11, 17} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (C := ({3, 13} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 13 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 11, 17} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 29
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((8640 : ℚ) / 5423) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({3, 11, 17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((8640 : ℚ) / 5423) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 16269 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({3, 11, 17} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({3, 11, 17} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({3, 11, 17} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 29 then 1 else 1) p) = 16269 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 10092 ≤ D := by
        have hED0 : w8Cofactor D 29 * 29 ^ D.factorization 29 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 29)
        have hres0 : 12 * 29 ≤ w8Cofactor D 29 :=
          hres 29 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 29 ^ 1 ≤ 29 ^ D.factorization 29 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 29 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 29) * 29 ^ 1 ≤ w8Cofactor D 29 * 29 ^ D.factorization 29 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 10092 = (12 * 29) * 29 ^ 1 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 29 * 29 ≤ D := by
        have hresq : 12 * 29 ≤ D' := by
          have h1 := hres 29 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 29 * 29 = 29 * (12 * 29) := by ring
          _ ≤ 29 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({3, 29} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
      · omega
    have hmissD' : ∀ r ∈ ({19, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({19, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({19, 23} : Finset ℕ) ⊆ (∏ r ∈ ({19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({19, 23} : Finset ℕ), r) = 437 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({3, 11, 17} : Finset ℕ)) (w20Kappa 19 ({3, 29} : Finset ℕ)) = ((288 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({3, 11, 17} : Finset ℕ)) 19 = ((31 : ℚ) / 561) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 11, 17} : Finset ℕ))) ×ˢ ((insert 29 ({3, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 17), (11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 29 ({3, 11, 17} : Finset ℕ)) (w20Kappa 23 ({3, 29} : Finset ℕ)) = ((288 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 29 ({3, 11, 17} : Finset ℕ)) 23 = ((31 : ℚ) / 561) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 11, 17} : Finset ℕ))) ×ˢ ((insert 29 ({3, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 17), (11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((8640 : ℚ) / 5423)) + (51 : ℚ) / (16269 : ℚ) ≤
        ∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((8640 : ℚ) / 5423) - (w20Fprod (insert 29 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 11, 17} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (C := ({3, 29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 11, 17} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_3_b2 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({3, 11, 17} : Finset ℕ)) (hb3 : ¬ D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hqD' : ¬ q ∣ D' := fun h => hqM (dvd_trans h hD'dvdMc)
  have hvq1 : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
    intro s hs
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 11, 17} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqPV : q ∉ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsB] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hcofDq : w8Cofactor D q = D' := by
    unfold w8Cofactor
    rw [hvq1, pow_one, hDeq]
    exact Nat.mul_div_cancel_left D' hq.pos
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 5
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((1872 : ℚ) / 935) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({3, 11, 17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((1872 : ℚ) / 935) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    exfalso
    have hIlt : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 (by omega)
    linarith [ht, hIlt]
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 7
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((2496 : ℚ) / 1309) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 7 ({3, 11, 17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((2496 : ℚ) / 1309) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 11781 ≤ D := by
      have hprodle : (∏ p ∈ (insert 7 ({3, 11, 17} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 7 ({3, 11, 17} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 7 ({3, 11, 17} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else 1) p) = 11781 := by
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
      have h12q : 12 * 7 * 7 ≤ D := by
        have hresq : 12 * 7 ≤ D' := by
          have h1 := hres 7 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 7 * 7 = 7 * (12 * 7) := by ring
          _ ≤ 7 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({7} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({19, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({19, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 7)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({19, 23} : Finset ℕ) ⊆ (∏ r ∈ ({19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({19, 23} : Finset ℕ), r) = 437 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 7 ({3, 11, 17} : Finset ℕ)) (w20Kappa 19 ({7} : Finset ℕ)) = ((2496 : ℚ) / 1309) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 7 ({3, 11, 17} : Finset ℕ)) 19 = ((488 : ℚ) / 3927) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 11, 17} : Finset ℕ))) ×ˢ ((insert 7 ({3, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 17), (3, 7), (11, 17), (7, 11), (7, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 7 ({3, 11, 17} : Finset ℕ)) (w20Kappa 23 ({7} : Finset ℕ)) = ((2496 : ℚ) / 1309) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 7 ({3, 11, 17} : Finset ℕ)) 23 = ((43 : ℚ) / 561) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 11, 17} : Finset ℕ))) ×ˢ ((insert 7 ({3, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 17), (11, 17), (7, 11), (7, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((2496 : ℚ) / 1309)) + (51 : ℚ) / (11781 : ℚ) ≤
        ∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((2496 : ℚ) / 1309) - (w20Fprod (insert 7 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 11, 17} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (C := ({7} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 7 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 11, 17} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 13
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((336 : ℚ) / 187) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 13 ({3, 11, 17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((336 : ℚ) / 187) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 21879 ≤ D := by
      have hprodle : (∏ p ∈ (insert 13 ({3, 11, 17} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 13 ({3, 11, 17} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 13 ({3, 11, 17} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else 1) p) = 21879 := by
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
      have h12q : 12 * 13 * 13 ≤ D := by
        have hresq : 12 * 13 ≤ D' := by
          have h1 := hres 13 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 13 * 13 = 13 * (12 * 13) := by ring
          _ ≤ 13 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({13} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({19, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({19, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 13)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({19, 23} : Finset ℕ) ⊆ (∏ r ∈ ({19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({19, 23} : Finset ℕ), r) = 437 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 13 ({3, 11, 17} : Finset ℕ)) (w20Kappa 19 ({13} : Finset ℕ)) = ((336 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 13 ({3, 11, 17} : Finset ℕ)) 19 = ((674 : ℚ) / 7293) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 11, 17} : Finset ℕ))) ×ˢ ((insert 13 ({3, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 17), (3, 13), (11, 17), (11, 13), (13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 13 ({3, 11, 17} : Finset ℕ)) (w20Kappa 23 ({13} : Finset ℕ)) = ((336 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 13 ({3, 11, 17} : Finset ℕ)) 23 = ((674 : ℚ) / 7293) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 11, 17} : Finset ℕ))) ×ˢ ((insert 13 ({3, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 17), (3, 13), (11, 17), (11, 13), (13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((336 : ℚ) / 187)) + (51 : ℚ) / (21879 : ℚ) ≤
        ∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((336 : ℚ) / 187) - (w20Fprod (insert 13 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 11, 17} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (C := ({13} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 13 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 11, 17} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 29
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((9360 : ℚ) / 5423) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({3, 11, 17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((9360 : ℚ) / 5423) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 48807 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({3, 11, 17} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({3, 11, 17} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({3, 11, 17} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 17 then 1 else if p = 29 then 1 else 1) p) = 48807 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 10092 ≤ D := by
        have hED0 : w8Cofactor D 29 * 29 ^ D.factorization 29 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 29)
        have hres0 : 12 * 29 ≤ w8Cofactor D 29 :=
          hres 29 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 29 ^ 1 ≤ 29 ^ D.factorization 29 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 29 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 29) * 29 ^ 1 ≤ w8Cofactor D 29 * 29 ^ D.factorization 29 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 10092 = (12 * 29) * 29 ^ 1 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 29 * 29 ≤ D := by
        have hresq : 12 * 29 ≤ D' := by
          have h1 := hres 29 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 29 * 29 = 29 * (12 * 29) := by ring
          _ ≤ 29 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({29} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({19, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({19, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({19, 23} : Finset ℕ) ⊆ (∏ r ∈ ({19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({19, 23} : Finset ℕ), r) = 437 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({3, 11, 17} : Finset ℕ)) (w20Kappa 19 ({29} : Finset ℕ)) = ((312 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({3, 11, 17} : Finset ℕ)) 19 = ((31 : ℚ) / 561) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 11, 17} : Finset ℕ))) ×ˢ ((insert 29 ({3, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 17), (11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 29 ({3, 11, 17} : Finset ℕ)) (w20Kappa 23 ({29} : Finset ℕ)) = ((312 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 29 ({3, 11, 17} : Finset ℕ)) 23 = ((31 : ℚ) / 561) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 11, 17} : Finset ℕ))) ×ˢ ((insert 29 ({3, 11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 17), (11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((9360 : ℚ) / 5423)) + (51 : ℚ) / (48807 : ℚ) ≤
        ∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((9360 : ℚ) / 5423) - (w20Fprod (insert 29 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 11, 17} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (C := ({29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({3, 11, 17} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 11, 17} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_4_b1 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({3, 11, 19, 23} : Finset ℕ)) (hb3 : D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hqD' : ¬ q ∣ D' := fun h => hqM (dvd_trans h hD'dvdMc)
  have hvq1 : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
    intro s hs
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 11, 19, 23} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqPV : q ∉ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsB] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hcofDq : w8Cofactor D q = D' := by
    unfold w8Cofactor
    rw [hvq1, pow_one, hDeq]
    exact Nat.mul_div_cancel_left D' hq.pos
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 5
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((9216 : ℚ) / 4807) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({3, 11, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((9216 : ℚ) / 4807) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 72105 ≤ D := by
      have hprodle : (∏ p ∈ (insert 5 ({3, 11, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 5 ({3, 11, 19, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 5 ({3, 11, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 72105 := by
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
      have h12q : 12 * 5 * 5 ≤ D := by
        have hresq : 12 * 5 ≤ D' := by
          have h1 := hres 5 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 5 * 5 = 5 * (12 * 5) := by ring
          _ ≤ 5 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({3, 5} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
      · omega
    have hmissD' : ∀ r ∈ ({17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 5)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({17} : Finset ℕ) ⊆ (∏ r ∈ ({17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17} : Finset ℕ), r) = 17 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 5 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa 17 ({3, 5} : Finset ℕ)) = ((96 : ℚ) / 55) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 5 ({3, 11, 19, 23} : Finset ℕ)) 17 = ((8 : ℚ) / 165) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3, 11, 19, 23} : Finset ℕ))) ×ˢ ((insert 5 ({3, 11, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11), (5, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((9216 : ℚ) / 4807)) + (51 : ℚ) / (72105 : ℚ) ≤
        ∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((9216 : ℚ) / 4807) - (w20Fprod (insert 5 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)) - w20Cross2 (insert 5 ({3, 11, 19, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (C := ({3, 5} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 5 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)) - w20Cross2 (insert 5 ({3, 11, 19, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 7
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((61440 : ℚ) / 33649) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 7 ({3, 11, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((61440 : ℚ) / 33649) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 100947 ≤ D := by
      have hprodle : (∏ p ∈ (insert 7 ({3, 11, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 7 ({3, 11, 19, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 7 ({3, 11, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 100947 := by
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
      have h12q : 12 * 7 * 7 ≤ D := by
        have hresq : 12 * 7 ≤ D' := by
          have h1 := hres 7 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 7 * 7 = 7 * (12 * 7) := by ring
          _ ≤ 7 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({3, 7} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
      · omega
    have hmissD' : ∀ r ∈ ({17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 7)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({17} : Finset ℕ) ⊆ (∏ r ∈ ({17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17} : Finset ℕ), r) = 17 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 7 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa 17 ({3, 7} : Finset ℕ)) = ((128 : ℚ) / 77) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 7 ({3, 11, 19, 23} : Finset ℕ)) 17 = ((1 : ℚ) / 11) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 11, 19, 23} : Finset ℕ))) ×ˢ ((insert 7 ({3, 11, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11), (3, 7), (7, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((61440 : ℚ) / 33649)) + (51 : ℚ) / (100947 : ℚ) ≤
        ∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((61440 : ℚ) / 33649) - (w20Fprod (insert 7 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 11, 19, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (C := ({3, 7} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 7 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 11, 19, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 13
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((107520 : ℚ) / 62491) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 13 ({3, 11, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((107520 : ℚ) / 62491) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 187473 ≤ D := by
      have hprodle : (∏ p ∈ (insert 13 ({3, 11, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 13 ({3, 11, 19, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 13 ({3, 11, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 187473 := by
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
      have h12q : 12 * 13 * 13 ≤ D := by
        have hresq : 12 * 13 ≤ D' := by
          have h1 := hres 13 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 13 * 13 = 13 * (12 * 13) := by ring
          _ ≤ 13 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({3, 13} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
      · omega
    have hmissD' : ∀ r ∈ ({17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 13)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({17} : Finset ℕ) ⊆ (∏ r ∈ ({17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17} : Finset ℕ), r) = 17 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 13 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa 17 ({3, 13} : Finset ℕ)) = ((224 : ℚ) / 143) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 13 ({3, 11, 19, 23} : Finset ℕ)) 17 = ((9 : ℚ) / 143) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 11, 19, 23} : Finset ℕ))) ×ˢ ((insert 13 ({3, 11, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11), (3, 13), (11, 13)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((107520 : ℚ) / 62491)) + (51 : ℚ) / (187473 : ℚ) ≤
        ∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((107520 : ℚ) / 62491) - (w20Fprod (insert 13 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 11, 19, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (C := ({3, 13} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 13 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 11, 19, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 29
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((230400 : ℚ) / 139403) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({3, 11, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((230400 : ℚ) / 139403) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 418209 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({3, 11, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({3, 11, 19, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({3, 11, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p) = 418209 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 10092 ≤ D := by
        have hED0 : w8Cofactor D 29 * 29 ^ D.factorization 29 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 29)
        have hres0 : 12 * 29 ≤ w8Cofactor D 29 :=
          hres 29 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 29 ^ 1 ≤ 29 ^ D.factorization 29 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 29 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 29) * 29 ^ 1 ≤ w8Cofactor D 29 * 29 ^ D.factorization 29 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 10092 = (12 * 29) * 29 ^ 1 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 29 * 29 ≤ D := by
        have hresq : 12 * 29 ≤ D' := by
          have h1 := hres 29 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 29 * 29 = 29 * (12 * 29) := by ring
          _ ≤ 29 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({3, 29} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
      · omega
    have hmissD' : ∀ r ∈ ({17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({17} : Finset ℕ) ⊆ (∏ r ∈ ({17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17} : Finset ℕ), r) = 17 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa 17 ({3, 29} : Finset ℕ)) = ((16 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({3, 11, 19, 23} : Finset ℕ)) 17 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 11, 19, 23} : Finset ℕ))) ×ˢ ((insert 29 ({3, 11, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((230400 : ℚ) / 139403)) + (51 : ℚ) / (418209 : ℚ) ≤
        ∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((230400 : ℚ) / 139403) - (w20Fprod (insert 29 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 11, 19, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (C := ({3, 29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 11, 19, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_4_b2 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({3, 11, 19, 23} : Finset ℕ)) (hb3 : ¬ D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hqD' : ¬ q ∣ D' := fun h => hqM (dvd_trans h hD'dvdMc)
  have hvq1 : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
    intro s hs
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 11, 19, 23} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqPV : q ∉ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsB] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hcofDq : w8Cofactor D q = D' := by
    unfold w8Cofactor
    rw [hvq1, pow_one, hDeq]
    exact Nat.mul_div_cancel_left D' hq.pos
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 5 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 5
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((9984 : ℚ) / 4807) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 5 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({3, 11, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 5 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((9984 : ℚ) / 4807) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    exfalso
    have hIlt : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 (by omega)
    linarith [ht, hIlt]
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 7
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((66560 : ℚ) / 33649) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 7 ({3, 11, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((66560 : ℚ) / 33649) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 302841 ≤ D := by
      have hprodle : (∏ p ∈ (insert 7 ({3, 11, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 7 ({3, 11, 19, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 7 ({3, 11, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 302841 := by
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
      have h12q : 12 * 7 * 7 ≤ D := by
        have hresq : 12 * 7 ≤ D' := by
          have h1 := hres 7 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 7 * 7 = 7 * (12 * 7) := by ring
          _ ≤ 7 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({7} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 7)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({17} : Finset ℕ) ⊆ (∏ r ∈ ({17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17} : Finset ℕ), r) = 17 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 7 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa 17 ({7} : Finset ℕ)) = ((416 : ℚ) / 231) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 7 ({3, 11, 19, 23} : Finset ℕ)) 17 = ((1 : ℚ) / 11) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 11, 19, 23} : Finset ℕ))) ×ˢ ((insert 7 ({3, 11, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11), (3, 7), (7, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((66560 : ℚ) / 33649)) + (51 : ℚ) / (302841 : ℚ) ≤
        ∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((66560 : ℚ) / 33649) - (w20Fprod (insert 7 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 11, 19, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (C := ({7} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 7 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 11, 19, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 13
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((8960 : ℚ) / 4807) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 13 ({3, 11, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((8960 : ℚ) / 4807) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 562419 ≤ D := by
      have hprodle : (∏ p ∈ (insert 13 ({3, 11, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 13 ({3, 11, 19, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 13 ({3, 11, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 562419 := by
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
      have h12q : 12 * 13 * 13 ≤ D := by
        have hresq : 12 * 13 ≤ D' := by
          have h1 := hres 13 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 13 * 13 = 13 * (12 * 13) := by ring
          _ ≤ 13 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({13} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 13)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({17} : Finset ℕ) ⊆ (∏ r ∈ ({17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17} : Finset ℕ), r) = 17 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 13 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa 17 ({13} : Finset ℕ)) = ((56 : ℚ) / 33) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 13 ({3, 11, 19, 23} : Finset ℕ)) 17 = ((9 : ℚ) / 143) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 11, 19, 23} : Finset ℕ))) ×ˢ ((insert 13 ({3, 11, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11), (3, 13), (11, 13)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((8960 : ℚ) / 4807)) + (51 : ℚ) / (562419 : ℚ) ≤
        ∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((8960 : ℚ) / 4807) - (w20Fprod (insert 13 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 11, 19, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (C := ({13} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 13 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 11, 19, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 29
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((249600 : ℚ) / 139403) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({3, 11, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((249600 : ℚ) / 139403) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 1254627 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({3, 11, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({3, 11, 19, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({3, 11, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p) = 1254627 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 10092 ≤ D := by
        have hED0 : w8Cofactor D 29 * 29 ^ D.factorization 29 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 29)
        have hres0 : 12 * 29 ≤ w8Cofactor D 29 :=
          hres 29 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 29 ^ 1 ≤ 29 ^ D.factorization 29 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 29 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 29) * 29 ^ 1 ≤ w8Cofactor D 29 * 29 ^ D.factorization 29 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 10092 = (12 * 29) * 29 ^ 1 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 29 * 29 ≤ D := by
        have hresq : 12 * 29 ≤ D' := by
          have h1 := hres 29 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 29 * 29 = 29 * (12 * 29) := by ring
          _ ≤ 29 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({29} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({17} : Finset ℕ) ⊆ (∏ r ∈ ({17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17} : Finset ℕ), r) = 17 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa 17 ({29} : Finset ℕ)) = ((52 : ℚ) / 33) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({3, 11, 19, 23} : Finset ℕ)) 17 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 11, 19, 23} : Finset ℕ))) ×ˢ ((insert 29 ({3, 11, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((249600 : ℚ) / 139403)) + (51 : ℚ) / (1254627 : ℚ) ≤
        ∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((249600 : ℚ) / 139403) - (w20Fprod (insert 29 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 11, 19, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (C := ({29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({3, 11, 19, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 11, 19, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_5_b1 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({3, 11, 19} : Finset ℕ)) (hb3 : D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hqD' : ¬ q ∣ D' := fun h => hqM (dvd_trans h hD'dvdMc)
  have hvq1 : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
    intro s hs
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 11, 19} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqPV : q ∉ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsB] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hcofDq : w8Cofactor D q = D' := by
    unfold w8Cofactor
    rw [hvq1, pow_one, hDeq]
    exact Nat.mul_div_cancel_left D' hq.pos
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 11 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 5
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((384 : ℚ) / 209) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 11 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({3, 11, 19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 11 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((384 : ℚ) / 209) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 4332 ≤ D := by
      have hprodle : (∏ p ∈ (insert 5 ({3, 11, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 11 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 5 ({3, 11, 19} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 5 ({3, 11, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 11 then 1 else if p = 19 then 1 else 1) p) = 3135 := by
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
      have h12q : 12 * 5 * 5 ≤ D := by
        have hresq : 12 * 5 ≤ D' := by
          have h1 := hres 5 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 5 * 5 = 5 * (12 * 5) := by ring
          _ ≤ 5 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({3, 5} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
      · omega
    have hmissD' : ∀ r ∈ ({17, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({17, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({17, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({17, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 5)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({17, 23} : Finset ℕ) ⊆ (∏ r ∈ ({17, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17, 23} : Finset ℕ), r) = 391 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 5 ({3, 11, 19} : Finset ℕ)) (w20Kappa 17 ({3, 5} : Finset ℕ)) = ((96 : ℚ) / 55) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 5 ({3, 11, 19} : Finset ℕ)) 17 = ((8 : ℚ) / 165) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3, 11, 19} : Finset ℕ))) ×ˢ ((insert 5 ({3, 11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11), (5, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 5 ({3, 11, 19} : Finset ℕ)) (w20Kappa 23 ({3, 5} : Finset ℕ)) = ((384 : ℚ) / 209) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 5 ({3, 11, 19} : Finset ℕ)) 23 = ((17 : ℚ) / 209) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3, 11, 19} : Finset ℕ))) ×ˢ ((insert 5 ({3, 11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 19), (11, 19), (5, 11), (5, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((384 : ℚ) / 209)) + (51 : ℚ) / (4332 : ℚ) ≤
        ∑ s ∈ ({17, 23} : Finset ℕ), (s : ℚ) * (((384 : ℚ) / 209) - (w20Fprod (insert 5 ({3, 11, 19} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)) - w20Cross2 (insert 5 ({3, 11, 19} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (C := ({3, 5} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 5 ({3, 11, 19} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)) - w20Cross2 (insert 5 ({3, 11, 19} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 7
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((2560 : ℚ) / 1463) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 7 ({3, 11, 19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((2560 : ℚ) / 1463) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 4389 ≤ D := by
      have hprodle : (∏ p ∈ (insert 7 ({3, 11, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 7 ({3, 11, 19} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 7 ({3, 11, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 19 then 1 else 1) p) = 4389 := by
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
      have h12q : 12 * 7 * 7 ≤ D := by
        have hresq : 12 * 7 ≤ D' := by
          have h1 := hres 7 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 7 * 7 = 7 * (12 * 7) := by ring
          _ ≤ 7 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({3, 7} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
      · omega
    have hmissD' : ∀ r ∈ ({17, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({17, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({17, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({17, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 7)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({17, 23} : Finset ℕ) ⊆ (∏ r ∈ ({17, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17, 23} : Finset ℕ), r) = 391 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 7 ({3, 11, 19} : Finset ℕ)) (w20Kappa 17 ({3, 7} : Finset ℕ)) = ((128 : ℚ) / 77) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 7 ({3, 11, 19} : Finset ℕ)) 17 = ((1 : ℚ) / 11) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 11, 19} : Finset ℕ))) ×ˢ ((insert 7 ({3, 11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11), (3, 7), (7, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 7 ({3, 11, 19} : Finset ℕ)) (w20Kappa 23 ({3, 7} : Finset ℕ)) = ((2560 : ℚ) / 1463) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 7 ({3, 11, 19} : Finset ℕ)) 23 = ((107 : ℚ) / 1463) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 11, 19} : Finset ℕ))) ×ˢ ((insert 7 ({3, 11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 19), (11, 19), (7, 11), (7, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((2560 : ℚ) / 1463)) + (51 : ℚ) / (4389 : ℚ) ≤
        ∑ s ∈ ({17, 23} : Finset ℕ), (s : ℚ) * (((2560 : ℚ) / 1463) - (w20Fprod (insert 7 ({3, 11, 19} : Finset ℕ)) (w20Kappa s ({3, 7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 11, 19} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (C := ({3, 7} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 7 ({3, 11, 19} : Finset ℕ)) (w20Kappa s ({3, 7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 11, 19} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 13
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((4480 : ℚ) / 2717) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 13 ({3, 11, 19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((4480 : ℚ) / 2717) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 8151 ≤ D := by
      have hprodle : (∏ p ∈ (insert 13 ({3, 11, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 13 ({3, 11, 19} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 13 ({3, 11, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 19 then 1 else 1) p) = 8151 := by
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
      have h12q : 12 * 13 * 13 ≤ D := by
        have hresq : 12 * 13 ≤ D' := by
          have h1 := hres 13 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 13 * 13 = 13 * (12 * 13) := by ring
          _ ≤ 13 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({3, 13} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
      · omega
    have hmissD' : ∀ r ∈ ({17, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({17, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({17, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({17, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 13)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({17, 23} : Finset ℕ) ⊆ (∏ r ∈ ({17, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17, 23} : Finset ℕ), r) = 391 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 13 ({3, 11, 19} : Finset ℕ)) (w20Kappa 17 ({3, 13} : Finset ℕ)) = ((224 : ℚ) / 143) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 13 ({3, 11, 19} : Finset ℕ)) 17 = ((9 : ℚ) / 143) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 11, 19} : Finset ℕ))) ×ˢ ((insert 13 ({3, 11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11), (3, 13), (11, 13)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 13 ({3, 11, 19} : Finset ℕ)) (w20Kappa 23 ({3, 13} : Finset ℕ)) = ((4480 : ℚ) / 2717) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 13 ({3, 11, 19} : Finset ℕ)) 23 = ((56 : ℚ) / 627) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 11, 19} : Finset ℕ))) ×ˢ ((insert 13 ({3, 11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 19), (3, 13), (11, 19), (11, 13), (13, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((4480 : ℚ) / 2717)) + (51 : ℚ) / (8151 : ℚ) ≤
        ∑ s ∈ ({17, 23} : Finset ℕ), (s : ℚ) * (((4480 : ℚ) / 2717) - (w20Fprod (insert 13 ({3, 11, 19} : Finset ℕ)) (w20Kappa s ({3, 13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 11, 19} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (C := ({3, 13} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 13 ({3, 11, 19} : Finset ℕ)) (w20Kappa s ({3, 13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 11, 19} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 29
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((9600 : ℚ) / 6061) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({3, 11, 19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((9600 : ℚ) / 6061) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 18183 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({3, 11, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({3, 11, 19} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({3, 11, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) p) = 18183 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 10092 ≤ D := by
        have hED0 : w8Cofactor D 29 * 29 ^ D.factorization 29 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 29)
        have hres0 : 12 * 29 ≤ w8Cofactor D 29 :=
          hres 29 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 29 ^ 1 ≤ 29 ^ D.factorization 29 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 29 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 29) * 29 ^ 1 ≤ w8Cofactor D 29 * 29 ^ D.factorization 29 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 10092 = (12 * 29) * 29 ^ 1 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 29 * 29 ≤ D := by
        have hresq : 12 * 29 ≤ D' := by
          have h1 := hres 29 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 29 * 29 = 29 * (12 * 29) := by ring
          _ ≤ 29 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({3, 29} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
      · omega
    have hmissD' : ∀ r ∈ ({17, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({17, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({17, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({17, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({17, 23} : Finset ℕ) ⊆ (∏ r ∈ ({17, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17, 23} : Finset ℕ), r) = 391 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({3, 11, 19} : Finset ℕ)) (w20Kappa 17 ({3, 29} : Finset ℕ)) = ((16 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({3, 11, 19} : Finset ℕ)) 17 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 11, 19} : Finset ℕ))) ×ˢ ((insert 29 ({3, 11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 29 ({3, 11, 19} : Finset ℕ)) (w20Kappa 23 ({3, 29} : Finset ℕ)) = ((320 : ℚ) / 209) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 29 ({3, 11, 19} : Finset ℕ)) 23 = ((1 : ℚ) / 19) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 11, 19} : Finset ℕ))) ×ˢ ((insert 29 ({3, 11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 19), (11, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((9600 : ℚ) / 6061)) + (51 : ℚ) / (18183 : ℚ) ≤
        ∑ s ∈ ({17, 23} : Finset ℕ), (s : ℚ) * (((9600 : ℚ) / 6061) - (w20Fprod (insert 29 ({3, 11, 19} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 11, 19} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (C := ({3, 29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({3, 11, 19} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 11, 19} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_5_b2 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({3, 11, 19} : Finset ℕ)) (hb3 : ¬ D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hqD' : ¬ q ∣ D' := fun h => hqM (dvd_trans h hD'dvdMc)
  have hvq1 : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
    intro s hs
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 11, 19} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqPV : q ∉ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsB] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hcofDq : w8Cofactor D q = D' := by
    unfold w8Cofactor
    rw [hvq1, pow_one, hDeq]
    exact Nat.mul_div_cancel_left D' hq.pos
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 5 then 1 else if p = 11 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 5
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((416 : ℚ) / 209) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 5 then 1 else if p = 11 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({3, 11, 19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 5 then 1 else if p = 11 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((416 : ℚ) / 209) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 9405 ≤ D := by
      have hprodle : (∏ p ∈ (insert 5 ({3, 11, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 5 then 1 else if p = 11 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 5 ({3, 11, 19} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 5 ({3, 11, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 5 then 1 else if p = 11 then 1 else if p = 19 then 1 else 1) p) = 9405 := by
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
      have h12q : 12 * 5 * 5 ≤ D := by
        have hresq : 12 * 5 ≤ D' := by
          have h1 := hres 5 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 5 * 5 = 5 * (12 * 5) := by ring
          _ ≤ 5 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({5} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({17, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({17, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({17, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({17, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 5)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({17, 23} : Finset ℕ) ⊆ (∏ r ∈ ({17, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17, 23} : Finset ℕ), r) = 391 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 5 ({3, 11, 19} : Finset ℕ)) (w20Kappa 17 ({5} : Finset ℕ)) = ((104 : ℚ) / 55) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 5 ({3, 11, 19} : Finset ℕ)) 17 = ((8 : ℚ) / 165) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3, 11, 19} : Finset ℕ))) ×ˢ ((insert 5 ({3, 11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11), (5, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 5 ({3, 11, 19} : Finset ℕ)) (w20Kappa 23 ({5} : Finset ℕ)) = ((416 : ℚ) / 209) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 5 ({3, 11, 19} : Finset ℕ)) 23 = ((17 : ℚ) / 209) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3, 11, 19} : Finset ℕ))) ×ˢ ((insert 5 ({3, 11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 19), (11, 19), (5, 11), (5, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((416 : ℚ) / 209)) + (51 : ℚ) / (9405 : ℚ) ≤
        ∑ s ∈ ({17, 23} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 209) - (w20Fprod (insert 5 ({3, 11, 19} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({3, 11, 19} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (C := ({5} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 5 ({3, 11, 19} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({3, 11, 19} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 7
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((8320 : ℚ) / 4389) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 7 ({3, 11, 19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((8320 : ℚ) / 4389) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 13167 ≤ D := by
      have hprodle : (∏ p ∈ (insert 7 ({3, 11, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 7 ({3, 11, 19} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 7 ({3, 11, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else if p = 19 then 1 else 1) p) = 13167 := by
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
      have h12q : 12 * 7 * 7 ≤ D := by
        have hresq : 12 * 7 ≤ D' := by
          have h1 := hres 7 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 7 * 7 = 7 * (12 * 7) := by ring
          _ ≤ 7 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({7} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({17, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({17, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({17, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({17, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 7)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({17, 23} : Finset ℕ) ⊆ (∏ r ∈ ({17, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17, 23} : Finset ℕ), r) = 391 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 7 ({3, 11, 19} : Finset ℕ)) (w20Kappa 17 ({7} : Finset ℕ)) = ((416 : ℚ) / 231) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 7 ({3, 11, 19} : Finset ℕ)) 17 = ((1 : ℚ) / 11) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 11, 19} : Finset ℕ))) ×ˢ ((insert 7 ({3, 11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11), (3, 7), (7, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 7 ({3, 11, 19} : Finset ℕ)) (w20Kappa 23 ({7} : Finset ℕ)) = ((8320 : ℚ) / 4389) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 7 ({3, 11, 19} : Finset ℕ)) 23 = ((107 : ℚ) / 1463) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 11, 19} : Finset ℕ))) ×ˢ ((insert 7 ({3, 11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 19), (11, 19), (7, 11), (7, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((8320 : ℚ) / 4389)) + (51 : ℚ) / (13167 : ℚ) ≤
        ∑ s ∈ ({17, 23} : Finset ℕ), (s : ℚ) * (((8320 : ℚ) / 4389) - (w20Fprod (insert 7 ({3, 11, 19} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 11, 19} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (C := ({7} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 7 ({3, 11, 19} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 11, 19} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 13
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((1120 : ℚ) / 627) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 13 ({3, 11, 19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((1120 : ℚ) / 627) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 24453 ≤ D := by
      have hprodle : (∏ p ∈ (insert 13 ({3, 11, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 13 ({3, 11, 19} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 13 ({3, 11, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 19 then 1 else 1) p) = 24453 := by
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
      have h12q : 12 * 13 * 13 ≤ D := by
        have hresq : 12 * 13 ≤ D' := by
          have h1 := hres 13 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 13 * 13 = 13 * (12 * 13) := by ring
          _ ≤ 13 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({13} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({17, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({17, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({17, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({17, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 13)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({17, 23} : Finset ℕ) ⊆ (∏ r ∈ ({17, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17, 23} : Finset ℕ), r) = 391 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 13 ({3, 11, 19} : Finset ℕ)) (w20Kappa 17 ({13} : Finset ℕ)) = ((56 : ℚ) / 33) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 13 ({3, 11, 19} : Finset ℕ)) 17 = ((9 : ℚ) / 143) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 11, 19} : Finset ℕ))) ×ˢ ((insert 13 ({3, 11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11), (3, 13), (11, 13)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 13 ({3, 11, 19} : Finset ℕ)) (w20Kappa 23 ({13} : Finset ℕ)) = ((1120 : ℚ) / 627) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 13 ({3, 11, 19} : Finset ℕ)) 23 = ((56 : ℚ) / 627) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 11, 19} : Finset ℕ))) ×ˢ ((insert 13 ({3, 11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 19), (3, 13), (11, 19), (11, 13), (13, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((1120 : ℚ) / 627)) + (51 : ℚ) / (24453 : ℚ) ≤
        ∑ s ∈ ({17, 23} : Finset ℕ), (s : ℚ) * (((1120 : ℚ) / 627) - (w20Fprod (insert 13 ({3, 11, 19} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 11, 19} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (C := ({13} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 13 ({3, 11, 19} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 11, 19} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 29
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((10400 : ℚ) / 6061) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({3, 11, 19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((10400 : ℚ) / 6061) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 54549 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({3, 11, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({3, 11, 19} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({3, 11, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) p) = 54549 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 10092 ≤ D := by
        have hED0 : w8Cofactor D 29 * 29 ^ D.factorization 29 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 29)
        have hres0 : 12 * 29 ≤ w8Cofactor D 29 :=
          hres 29 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 29 ^ 1 ≤ 29 ^ D.factorization 29 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 29 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 29) * 29 ^ 1 ≤ w8Cofactor D 29 * 29 ^ D.factorization 29 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 10092 = (12 * 29) * 29 ^ 1 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 29 * 29 ≤ D := by
        have hresq : 12 * 29 ≤ D' := by
          have h1 := hres 29 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 29 * 29 = 29 * (12 * 29) := by ring
          _ ≤ 29 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({29} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({17, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({17, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({17, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({17, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({17, 23} : Finset ℕ) ⊆ (∏ r ∈ ({17, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17, 23} : Finset ℕ), r) = 391 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({3, 11, 19} : Finset ℕ)) (w20Kappa 17 ({29} : Finset ℕ)) = ((52 : ℚ) / 33) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({3, 11, 19} : Finset ℕ)) 17 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 11, 19} : Finset ℕ))) ×ˢ ((insert 29 ({3, 11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 29 ({3, 11, 19} : Finset ℕ)) (w20Kappa 23 ({29} : Finset ℕ)) = ((1040 : ℚ) / 627) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 29 ({3, 11, 19} : Finset ℕ)) 23 = ((1 : ℚ) / 19) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 11, 19} : Finset ℕ))) ×ˢ ((insert 29 ({3, 11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 19), (11, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((10400 : ℚ) / 6061)) + (51 : ℚ) / (54549 : ℚ) ≤
        ∑ s ∈ ({17, 23} : Finset ℕ), (s : ℚ) * (((10400 : ℚ) / 6061) - (w20Fprod (insert 29 ({3, 11, 19} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 11, 19} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (C := ({29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({3, 11, 19} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 11, 19} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_6_b1 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({3, 11, 23} : Finset ℕ)) (hb3 : D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hqD' : ¬ q ∣ D' := fun h => hqM (dvd_trans h hD'dvdMc)
  have hvq1 : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
    intro s hs
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 11, 23} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqPV : q ∉ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsB] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hcofDq : w8Cofactor D q = D' := by
    unfold w8Cofactor
    rw [hvq1, pow_one, hDeq]
    exact Nat.mul_div_cancel_left D' hq.pos
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 11 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 5
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((2304 : ℚ) / 1265) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 11 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({3, 11, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 11 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((2304 : ℚ) / 1265) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 6348 ≤ D := by
      have hprodle : (∏ p ∈ (insert 5 ({3, 11, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 11 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 5 ({3, 11, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 5 ({3, 11, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 11 then 1 else if p = 23 then 1 else 1) p) = 3795 := by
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
      have h12q : 12 * 5 * 5 ≤ D := by
        have hresq : 12 * 5 ≤ D' := by
          have h1 := hres 5 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 5 * 5 = 5 * (12 * 5) := by ring
          _ ≤ 5 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({3, 5} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
      · omega
    have hmissD' : ∀ r ∈ ({17, 19} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({17, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({17, 19} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({17, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 5)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({17, 19} : Finset ℕ) ⊆ (∏ r ∈ ({17, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17, 19} : Finset ℕ), r) = 323 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 5 ({3, 11, 23} : Finset ℕ)) (w20Kappa 17 ({3, 5} : Finset ℕ)) = ((96 : ℚ) / 55) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 5 ({3, 11, 23} : Finset ℕ)) 17 = ((8 : ℚ) / 165) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3, 11, 23} : Finset ℕ))) ×ˢ ((insert 5 ({3, 11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11), (5, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 5 ({3, 11, 23} : Finset ℕ)) (w20Kappa 19 ({3, 5} : Finset ℕ)) = ((96 : ℚ) / 55) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 5 ({3, 11, 23} : Finset ℕ)) 19 = ((8 : ℚ) / 165) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3, 11, 23} : Finset ℕ))) ×ˢ ((insert 5 ({3, 11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (5, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((2304 : ℚ) / 1265)) + (51 : ℚ) / (6348 : ℚ) ≤
        ∑ s ∈ ({17, 19} : Finset ℕ), (s : ℚ) * (((2304 : ℚ) / 1265) - (w20Fprod (insert 5 ({3, 11, 23} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)) - w20Cross2 (insert 5 ({3, 11, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (C := ({3, 5} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 5 ({3, 11, 23} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)) - w20Cross2 (insert 5 ({3, 11, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 7
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((3072 : ℚ) / 1771) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 7 ({3, 11, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((3072 : ℚ) / 1771) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 6348 ≤ D := by
      have hprodle : (∏ p ∈ (insert 7 ({3, 11, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 7 ({3, 11, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 7 ({3, 11, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else if p = 23 then 1 else 1) p) = 5313 := by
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
      have h12q : 12 * 7 * 7 ≤ D := by
        have hresq : 12 * 7 ≤ D' := by
          have h1 := hres 7 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 7 * 7 = 7 * (12 * 7) := by ring
          _ ≤ 7 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({3, 7} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
      · omega
    have hmissD' : ∀ r ∈ ({17, 19} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({17, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({17, 19} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({17, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 7)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({17, 19} : Finset ℕ) ⊆ (∏ r ∈ ({17, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17, 19} : Finset ℕ), r) = 323 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 7 ({3, 11, 23} : Finset ℕ)) (w20Kappa 17 ({3, 7} : Finset ℕ)) = ((128 : ℚ) / 77) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 7 ({3, 11, 23} : Finset ℕ)) 17 = ((1 : ℚ) / 11) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 11, 23} : Finset ℕ))) ×ˢ ((insert 7 ({3, 11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11), (3, 7), (7, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 7 ({3, 11, 23} : Finset ℕ)) (w20Kappa 19 ({3, 7} : Finset ℕ)) = ((128 : ℚ) / 77) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 7 ({3, 11, 23} : Finset ℕ)) 19 = ((1 : ℚ) / 11) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 11, 23} : Finset ℕ))) ×ˢ ((insert 7 ({3, 11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 7), (7, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((3072 : ℚ) / 1771)) + (51 : ℚ) / (6348 : ℚ) ≤
        ∑ s ∈ ({17, 19} : Finset ℕ), (s : ℚ) * (((3072 : ℚ) / 1771) - (w20Fprod (insert 7 ({3, 11, 23} : Finset ℕ)) (w20Kappa s ({3, 7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 11, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (C := ({3, 7} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 7 ({3, 11, 23} : Finset ℕ)) (w20Kappa s ({3, 7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 11, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 13
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((5376 : ℚ) / 3289) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 13 ({3, 11, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((5376 : ℚ) / 3289) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 9867 ≤ D := by
      have hprodle : (∏ p ∈ (insert 13 ({3, 11, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 13 ({3, 11, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 13 ({3, 11, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 23 then 1 else 1) p) = 9867 := by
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
      have h12q : 12 * 13 * 13 ≤ D := by
        have hresq : 12 * 13 ≤ D' := by
          have h1 := hres 13 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 13 * 13 = 13 * (12 * 13) := by ring
          _ ≤ 13 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({3, 13} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
      · omega
    have hmissD' : ∀ r ∈ ({17, 19} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({17, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({17, 19} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({17, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 13)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({17, 19} : Finset ℕ) ⊆ (∏ r ∈ ({17, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17, 19} : Finset ℕ), r) = 323 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 13 ({3, 11, 23} : Finset ℕ)) (w20Kappa 17 ({3, 13} : Finset ℕ)) = ((224 : ℚ) / 143) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 13 ({3, 11, 23} : Finset ℕ)) 17 = ((9 : ℚ) / 143) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 11, 23} : Finset ℕ))) ×ˢ ((insert 13 ({3, 11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11), (3, 13), (11, 13)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 13 ({3, 11, 23} : Finset ℕ)) (w20Kappa 19 ({3, 13} : Finset ℕ)) = ((224 : ℚ) / 143) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 13 ({3, 11, 23} : Finset ℕ)) 19 = ((9 : ℚ) / 143) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 11, 23} : Finset ℕ))) ×ˢ ((insert 13 ({3, 11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 13), (11, 13)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((5376 : ℚ) / 3289)) + (51 : ℚ) / (9867 : ℚ) ≤
        ∑ s ∈ ({17, 19} : Finset ℕ), (s : ℚ) * (((5376 : ℚ) / 3289) - (w20Fprod (insert 13 ({3, 11, 23} : Finset ℕ)) (w20Kappa s ({3, 13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 11, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (C := ({3, 13} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 13 ({3, 11, 23} : Finset ℕ)) (w20Kappa s ({3, 13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 11, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 29
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((11520 : ℚ) / 7337) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({3, 11, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((11520 : ℚ) / 7337) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 22011 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({3, 11, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({3, 11, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({3, 11, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 11 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p) = 22011 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 10092 ≤ D := by
        have hED0 : w8Cofactor D 29 * 29 ^ D.factorization 29 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 29)
        have hres0 : 12 * 29 ≤ w8Cofactor D 29 :=
          hres 29 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 29 ^ 1 ≤ 29 ^ D.factorization 29 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 29 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 29) * 29 ^ 1 ≤ w8Cofactor D 29 * 29 ^ D.factorization 29 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 10092 = (12 * 29) * 29 ^ 1 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 29 * 29 ≤ D := by
        have hresq : 12 * 29 ≤ D' := by
          have h1 := hres 29 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 29 * 29 = 29 * (12 * 29) := by ring
          _ ≤ 29 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({3, 29} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
      · omega
    have hmissD' : ∀ r ∈ ({17, 19} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({17, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({17, 19} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({17, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({17, 19} : Finset ℕ) ⊆ (∏ r ∈ ({17, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17, 19} : Finset ℕ), r) = 323 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({3, 11, 23} : Finset ℕ)) (w20Kappa 17 ({3, 29} : Finset ℕ)) = ((16 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({3, 11, 23} : Finset ℕ)) 17 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 11, 23} : Finset ℕ))) ×ˢ ((insert 29 ({3, 11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 29 ({3, 11, 23} : Finset ℕ)) (w20Kappa 19 ({3, 29} : Finset ℕ)) = ((16 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 29 ({3, 11, 23} : Finset ℕ)) 19 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 11, 23} : Finset ℕ))) ×ˢ ((insert 29 ({3, 11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((11520 : ℚ) / 7337)) + (51 : ℚ) / (22011 : ℚ) ≤
        ∑ s ∈ ({17, 19} : Finset ℕ), (s : ℚ) * (((11520 : ℚ) / 7337) - (w20Fprod (insert 29 ({3, 11, 23} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 11, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (C := ({3, 29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({3, 11, 23} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 11, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_6_b2 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({3, 11, 23} : Finset ℕ)) (hb3 : ¬ D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hqD' : ¬ q ∣ D' := fun h => hqM (dvd_trans h hD'dvdMc)
  have hvq1 : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
    intro s hs
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 11, 23} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqPV : q ∉ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsB] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hcofDq : w8Cofactor D q = D' := by
    unfold w8Cofactor
    rw [hvq1, pow_one, hDeq]
    exact Nat.mul_div_cancel_left D' hq.pos
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 5 then 1 else if p = 11 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 5
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((2496 : ℚ) / 1265) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 5 then 1 else if p = 11 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({3, 11, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 5 then 1 else if p = 11 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((2496 : ℚ) / 1265) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 11385 ≤ D := by
      have hprodle : (∏ p ∈ (insert 5 ({3, 11, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 5 then 1 else if p = 11 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 5 ({3, 11, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 5 ({3, 11, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 5 then 1 else if p = 11 then 1 else if p = 23 then 1 else 1) p) = 11385 := by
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
      have h12q : 12 * 5 * 5 ≤ D := by
        have hresq : 12 * 5 ≤ D' := by
          have h1 := hres 5 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 5 * 5 = 5 * (12 * 5) := by ring
          _ ≤ 5 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({5} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({17, 19} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({17, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({17, 19} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({17, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 5)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({17, 19} : Finset ℕ) ⊆ (∏ r ∈ ({17, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17, 19} : Finset ℕ), r) = 323 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 5 ({3, 11, 23} : Finset ℕ)) (w20Kappa 17 ({5} : Finset ℕ)) = ((104 : ℚ) / 55) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 5 ({3, 11, 23} : Finset ℕ)) 17 = ((8 : ℚ) / 165) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3, 11, 23} : Finset ℕ))) ×ˢ ((insert 5 ({3, 11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11), (5, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 5 ({3, 11, 23} : Finset ℕ)) (w20Kappa 19 ({5} : Finset ℕ)) = ((104 : ℚ) / 55) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 5 ({3, 11, 23} : Finset ℕ)) 19 = ((8 : ℚ) / 165) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3, 11, 23} : Finset ℕ))) ×ˢ ((insert 5 ({3, 11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (5, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((2496 : ℚ) / 1265)) + (51 : ℚ) / (11385 : ℚ) ≤
        ∑ s ∈ ({17, 19} : Finset ℕ), (s : ℚ) * (((2496 : ℚ) / 1265) - (w20Fprod (insert 5 ({3, 11, 23} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({3, 11, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (C := ({5} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 5 ({3, 11, 23} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({3, 11, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 7
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((3328 : ℚ) / 1771) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 7 ({3, 11, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((3328 : ℚ) / 1771) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 15939 ≤ D := by
      have hprodle : (∏ p ∈ (insert 7 ({3, 11, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 7 ({3, 11, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 7 ({3, 11, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else if p = 23 then 1 else 1) p) = 15939 := by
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
      have h12q : 12 * 7 * 7 ≤ D := by
        have hresq : 12 * 7 ≤ D' := by
          have h1 := hres 7 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 7 * 7 = 7 * (12 * 7) := by ring
          _ ≤ 7 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({7} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({17, 19} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({17, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({17, 19} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({17, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 7)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({17, 19} : Finset ℕ) ⊆ (∏ r ∈ ({17, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17, 19} : Finset ℕ), r) = 323 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 7 ({3, 11, 23} : Finset ℕ)) (w20Kappa 17 ({7} : Finset ℕ)) = ((416 : ℚ) / 231) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 7 ({3, 11, 23} : Finset ℕ)) 17 = ((1 : ℚ) / 11) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 11, 23} : Finset ℕ))) ×ˢ ((insert 7 ({3, 11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11), (3, 7), (7, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 7 ({3, 11, 23} : Finset ℕ)) (w20Kappa 19 ({7} : Finset ℕ)) = ((416 : ℚ) / 231) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 7 ({3, 11, 23} : Finset ℕ)) 19 = ((1 : ℚ) / 11) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 11, 23} : Finset ℕ))) ×ˢ ((insert 7 ({3, 11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 7), (7, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((3328 : ℚ) / 1771)) + (51 : ℚ) / (15939 : ℚ) ≤
        ∑ s ∈ ({17, 19} : Finset ℕ), (s : ℚ) * (((3328 : ℚ) / 1771) - (w20Fprod (insert 7 ({3, 11, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 11, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (C := ({7} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 7 ({3, 11, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 11, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 13
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((448 : ℚ) / 253) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 13 ({3, 11, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((448 : ℚ) / 253) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 29601 ≤ D := by
      have hprodle : (∏ p ∈ (insert 13 ({3, 11, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 13 ({3, 11, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 13 ({3, 11, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 13 then 1 else if p = 23 then 1 else 1) p) = 29601 := by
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
      have h12q : 12 * 13 * 13 ≤ D := by
        have hresq : 12 * 13 ≤ D' := by
          have h1 := hres 13 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 13 * 13 = 13 * (12 * 13) := by ring
          _ ≤ 13 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({13} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({17, 19} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({17, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({17, 19} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({17, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 13)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({17, 19} : Finset ℕ) ⊆ (∏ r ∈ ({17, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17, 19} : Finset ℕ), r) = 323 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 13 ({3, 11, 23} : Finset ℕ)) (w20Kappa 17 ({13} : Finset ℕ)) = ((56 : ℚ) / 33) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 13 ({3, 11, 23} : Finset ℕ)) 17 = ((9 : ℚ) / 143) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 11, 23} : Finset ℕ))) ×ˢ ((insert 13 ({3, 11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11), (3, 13), (11, 13)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 13 ({3, 11, 23} : Finset ℕ)) (w20Kappa 19 ({13} : Finset ℕ)) = ((56 : ℚ) / 33) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 13 ({3, 11, 23} : Finset ℕ)) 19 = ((9 : ℚ) / 143) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 11, 23} : Finset ℕ))) ×ˢ ((insert 13 ({3, 11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 13), (11, 13)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((448 : ℚ) / 253)) + (51 : ℚ) / (29601 : ℚ) ≤
        ∑ s ∈ ({17, 19} : Finset ℕ), (s : ℚ) * (((448 : ℚ) / 253) - (w20Fprod (insert 13 ({3, 11, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 11, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (C := ({13} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 13 ({3, 11, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 11, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 29
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((12480 : ℚ) / 7337) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({3, 11, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((12480 : ℚ) / 7337) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 66033 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({3, 11, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({3, 11, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({3, 11, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p) = 66033 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 10092 ≤ D := by
        have hED0 : w8Cofactor D 29 * 29 ^ D.factorization 29 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 29)
        have hres0 : 12 * 29 ≤ w8Cofactor D 29 :=
          hres 29 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 29 ^ 1 ≤ 29 ^ D.factorization 29 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 29 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 29) * 29 ^ 1 ≤ w8Cofactor D 29 * 29 ^ D.factorization 29 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 10092 = (12 * 29) * 29 ^ 1 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 29 * 29 ≤ D := by
        have hresq : 12 * 29 ≤ D' := by
          have h1 := hres 29 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 29 * 29 = 29 * (12 * 29) := by ring
          _ ≤ 29 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({29} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({17, 19} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({17, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({17, 19} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({17, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({17, 19} : Finset ℕ) ⊆ (∏ r ∈ ({17, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17, 19} : Finset ℕ), r) = 323 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({3, 11, 23} : Finset ℕ)) (w20Kappa 17 ({29} : Finset ℕ)) = ((52 : ℚ) / 33) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({3, 11, 23} : Finset ℕ)) 17 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 11, 23} : Finset ℕ))) ×ˢ ((insert 29 ({3, 11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 29 ({3, 11, 23} : Finset ℕ)) (w20Kappa 19 ({29} : Finset ℕ)) = ((52 : ℚ) / 33) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 29 ({3, 11, 23} : Finset ℕ)) 19 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 11, 23} : Finset ℕ))) ×ˢ ((insert 29 ({3, 11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((12480 : ℚ) / 7337)) + (51 : ℚ) / (66033 : ℚ) ≤
        ∑ s ∈ ({17, 19} : Finset ℕ), (s : ℚ) * (((12480 : ℚ) / 7337) - (w20Fprod (insert 29 ({3, 11, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 11, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (C := ({29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({3, 11, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 11, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_7_b1 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({3, 11} : Finset ℕ)) (hb3 : D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hqD' : ¬ q ∣ D' := fun h => hqM (dvd_trans h hD'dvdMc)
  have hvq1 : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
    intro s hs
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 11} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqPV : q ∉ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsB] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hcofDq : w8Cofactor D q = D' := by
    unfold w8Cofactor
    rw [hvq1, pow_one, hDeq]
    exact Nat.mul_div_cancel_left D' hq.pos
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    exfalso
    have h3ge : 3 ≤ D.factorization 3 := by
      rw [hexpD 3 (haqD 3 (by decide))]
      by_contra hvlt
      push_neg at hvlt
      have hDeqD' : D' = 3 ^ D'.factorization 3 * 11 ^ D'.factorization 11 := by
        have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
        rw [hSeq] at h
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
        exact h
      have hcof : w8Cofactor D 11 = 5 * 3 ^ D'.factorization 3 := by
        unfold w8Cofactor
        rw [hexpD 11 (haqD 11 (by decide))]
        nth_rewrite 1 [hDeq]
        nth_rewrite 1 [hDeqD']
        rw [show 5 * (3 ^ D'.factorization 3 * 11 ^ D'.factorization 11) =
            11 ^ D'.factorization 11 * (5 * 3 ^ D'.factorization 3) from by ring]
        exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 11 by norm_num))
      have hresb : 12 * 11 ≤ w8Cofactor D 11 :=
        hres 11 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1 5)
      rw [hcof] at hresb
      have hpow : 5 * 3 ^ D'.factorization 3 ≤ 5 * 3 ^ (3 - 1) :=
        Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by norm_num) (by omega))
      norm_num at hpow hresb
      omega
    omega
  · -- q = 7
    exfalso
    have h3ge : 3 ≤ D.factorization 3 := by
      rw [hexpD 3 (haqD 3 (by decide))]
      by_contra hvlt
      push_neg at hvlt
      have hDeqD' : D' = 3 ^ D'.factorization 3 * 11 ^ D'.factorization 11 := by
        have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
        rw [hSeq] at h
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
        exact h
      have hcof : w8Cofactor D 11 = 7 * 3 ^ D'.factorization 3 := by
        unfold w8Cofactor
        rw [hexpD 11 (haqD 11 (by decide))]
        nth_rewrite 1 [hDeq]
        nth_rewrite 1 [hDeqD']
        rw [show 7 * (3 ^ D'.factorization 3 * 11 ^ D'.factorization 11) =
            11 ^ D'.factorization 11 * (7 * 3 ^ D'.factorization 3) from by ring]
        exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 11 by norm_num))
      have hresb : 12 * 11 ≤ w8Cofactor D 11 :=
        hres 11 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1 7)
      rw [hcof] at hresb
      have hpow : 7 * 3 ^ D'.factorization 3 ≤ 7 * 3 ^ (3 - 1) :=
        Nat.mul_le_mul_left 7 (Nat.pow_le_pow_right (by norm_num) (by omega))
      norm_num at hpow hresb
      omega
    omega
  · -- q = 13
    exfalso
    have h3ge : 3 ≤ D.factorization 3 := by
      rw [hexpD 3 (haqD 3 (by decide))]
      by_contra hvlt
      push_neg at hvlt
      have hDeqD' : D' = 3 ^ D'.factorization 3 * 11 ^ D'.factorization 11 := by
        have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
        rw [hSeq] at h
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
        exact h
      have hcof : w8Cofactor D 11 = 13 * 3 ^ D'.factorization 3 := by
        unfold w8Cofactor
        rw [hexpD 11 (haqD 11 (by decide))]
        nth_rewrite 1 [hDeq]
        nth_rewrite 1 [hDeqD']
        rw [show 13 * (3 ^ D'.factorization 3 * 11 ^ D'.factorization 11) =
            11 ^ D'.factorization 11 * (13 * 3 ^ D'.factorization 3) from by ring]
        exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 11 by norm_num))
      have hresb : 12 * 11 ≤ w8Cofactor D 11 :=
        hres 11 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1 13)
      rw [hcof] at hresb
      have hpow : 13 * 3 ^ D'.factorization 3 ≤ 13 * 3 ^ (3 - 1) :=
        Nat.mul_le_mul_left 13 (Nat.pow_le_pow_right (by norm_num) (by omega))
      norm_num at hpow hresb
      omega
    omega
  · -- q = 29
    exfalso
    have h3ge : 2 ≤ D.factorization 3 := by
      rw [hexpD 3 (haqD 3 (by decide))]
      by_contra hvlt
      push_neg at hvlt
      have hDeqD' : D' = 3 ^ D'.factorization 3 * 11 ^ D'.factorization 11 := by
        have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
        rw [hSeq] at h
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
        exact h
      have hcof : w8Cofactor D 11 = 29 * 3 ^ D'.factorization 3 := by
        unfold w8Cofactor
        rw [hexpD 11 (haqD 11 (by decide))]
        nth_rewrite 1 [hDeq]
        nth_rewrite 1 [hDeqD']
        rw [show 29 * (3 ^ D'.factorization 3 * 11 ^ D'.factorization 11) =
            11 ^ D'.factorization 11 * (29 * 3 ^ D'.factorization 3) from by ring]
        exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 11 by norm_num))
      have hresb : 12 * 11 ≤ w8Cofactor D 11 :=
        hres 11 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1 29)
      rw [hcof] at hresb
      have hpow : 29 * 3 ^ D'.factorization 3 ≤ 29 * 3 ^ (2 - 1) :=
        Nat.mul_le_mul_left 29 (Nat.pow_le_pow_right (by norm_num) (by omega))
      norm_num at hpow hresb
      omega
    omega

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_7_b2 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({3, 11} : Finset ℕ)) (hb3 : ¬ D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hqD' : ¬ q ∣ D' := fun h => hqM (dvd_trans h hD'dvdMc)
  have hvq1 : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
    intro s hs
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 11} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqPV : q ∉ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsB] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hcofDq : w8Cofactor D q = D' := by
    unfold w8Cofactor
    rw [hvq1, pow_one, hDeq]
    exact Nat.mul_div_cancel_left D' hq.pos
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 3 else if p = 5 then 1 else if p = 11 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 5
        omega
      · show 3 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 3 ^ D'.factorization 3 * 11 ^ D'.factorization 11 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 11 = 5 * 3 ^ D'.factorization 3 := by
          unfold w8Cofactor
          rw [hexpD 11 (haqD 11 (by decide))]
          nth_rewrite 1 [hDeq]
          nth_rewrite 1 [hDeqD']
          rw [show 5 * (3 ^ D'.factorization 3 * 11 ^ D'.factorization 11) =
              11 ^ D'.factorization 11 * (5 * 3 ^ D'.factorization 3) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 11 by norm_num))
        have hbD' : 11 ∣ D' := (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
        have hresb : 12 * 11 ≤ w8Cofactor D 11 :=
          hres 11 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right hbD' 5)
        rw [hcof] at hresb
        have hpow : 5 * 3 ^ D'.factorization 3 ≤ 5 * 3 ^ (3 - 1) :=
          Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at hpow hresb
        omega
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((64 : ℚ) / 33) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 3 else if p = 5 then 1 else if p = 11 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({3, 11} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 3 else if p = 5 then 1 else if p = 11 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((64 : ℚ) / 33) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 1485 ≤ D := by
      have hprodle : (∏ p ∈ (insert 5 ({3, 11} : Finset ℕ)), p ^ (fun p => if p = 3 then 3 else if p = 5 then 1 else if p = 11 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 5 ({3, 11} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 5 ({3, 11} : Finset ℕ)), p ^ (fun p => if p = 3 then 3 else if p = 5 then 1 else if p = 11 then 1 else 1) p) = 1485 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 1452 ≤ D := by
        have hED0 : w8Cofactor D 11 * 11 ^ D.factorization 11 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 11)
        have hres0 : 12 * 11 ≤ w8Cofactor D 11 :=
          hres 11 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 11 ^ 1 ≤ 11 ^ D.factorization 11 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 11 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 11) * 11 ^ 1 ≤ w8Cofactor D 11 * 11 ^ D.factorization 11 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 1452 = (12 * 11) * 11 ^ 1 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 5 * 5 ≤ D := by
        have hresq : 12 * 5 ≤ D' := by
          have h1 := hres 5 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 5 * 5 = 5 * (12 * 5) := by ring
          _ ≤ 5 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({5} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({17, 19, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({17, 19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({17, 19, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({17, 19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17, 19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17, 19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 5)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({17, 19, 23} : Finset ℕ) ⊆ (∏ r ∈ ({17, 19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17, 19, 23} : Finset ℕ), r) = 7429 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 5 ({3, 11} : Finset ℕ)) (w20Kappa 17 ({5} : Finset ℕ)) = ((104 : ℚ) / 55) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 5 ({3, 11} : Finset ℕ)) 17 = ((8 : ℚ) / 165) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3, 11} : Finset ℕ))) ×ˢ ((insert 5 ({3, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11), (5, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 5 ({3, 11} : Finset ℕ)) (w20Kappa 19 ({5} : Finset ℕ)) = ((104 : ℚ) / 55) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 5 ({3, 11} : Finset ℕ)) 19 = ((8 : ℚ) / 165) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3, 11} : Finset ℕ))) ×ˢ ((insert 5 ({3, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (5, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 5 ({3, 11} : Finset ℕ)) (w20Kappa 23 ({5} : Finset ℕ)) = ((104 : ℚ) / 55) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 5 ({3, 11} : Finset ℕ)) 23 = ((8 : ℚ) / 165) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3, 11} : Finset ℕ))) ×ˢ ((insert 5 ({3, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (5, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((64 : ℚ) / 33)) + (51 : ℚ) / (1485 : ℚ) ≤
        ∑ s ∈ ({17, 19, 23} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 33) - (w20Fprod (insert 5 ({3, 11} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({3, 11} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (C := ({5} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 5 ({3, 11} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({3, 11} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 3 else if p = 7 then 1 else if p = 11 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 7
        omega
      · show 3 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 3 ^ D'.factorization 3 * 11 ^ D'.factorization 11 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 11 = 7 * 3 ^ D'.factorization 3 := by
          unfold w8Cofactor
          rw [hexpD 11 (haqD 11 (by decide))]
          nth_rewrite 1 [hDeq]
          nth_rewrite 1 [hDeqD']
          rw [show 7 * (3 ^ D'.factorization 3 * 11 ^ D'.factorization 11) =
              11 ^ D'.factorization 11 * (7 * 3 ^ D'.factorization 3) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 11 by norm_num))
        have hbD' : 11 ∣ D' := (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
        have hresb : 12 * 11 ≤ w8Cofactor D 11 :=
          hres 11 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right hbD' 7)
        rw [hcof] at hresb
        have hpow : 7 * 3 ^ D'.factorization 3 ≤ 7 * 3 ^ (3 - 1) :=
          Nat.mul_le_mul_left 7 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at hpow hresb
        omega
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((1280 : ℚ) / 693) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 3 else if p = 7 then 1 else if p = 11 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 7 ({3, 11} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 3 else if p = 7 then 1 else if p = 11 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((1280 : ℚ) / 693) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 2079 ≤ D := by
      have hprodle : (∏ p ∈ (insert 7 ({3, 11} : Finset ℕ)), p ^ (fun p => if p = 3 then 3 else if p = 7 then 1 else if p = 11 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 7 ({3, 11} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 7 ({3, 11} : Finset ℕ)), p ^ (fun p => if p = 3 then 3 else if p = 7 then 1 else if p = 11 then 1 else 1) p) = 2079 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 1452 ≤ D := by
        have hED0 : w8Cofactor D 11 * 11 ^ D.factorization 11 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 11)
        have hres0 : 12 * 11 ≤ w8Cofactor D 11 :=
          hres 11 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 11 ^ 1 ≤ 11 ^ D.factorization 11 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 11 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 11) * 11 ^ 1 ≤ w8Cofactor D 11 * 11 ^ D.factorization 11 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 1452 = (12 * 11) * 11 ^ 1 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 7 * 7 ≤ D := by
        have hresq : 12 * 7 ≤ D' := by
          have h1 := hres 7 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 7 * 7 = 7 * (12 * 7) := by ring
          _ ≤ 7 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({7} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({17, 19, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({17, 19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({17, 19, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({17, 19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17, 19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17, 19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 7)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({17, 19, 23} : Finset ℕ) ⊆ (∏ r ∈ ({17, 19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17, 19, 23} : Finset ℕ), r) = 7429 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 7 ({3, 11} : Finset ℕ)) (w20Kappa 17 ({7} : Finset ℕ)) = ((416 : ℚ) / 231) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 7 ({3, 11} : Finset ℕ)) 17 = ((1 : ℚ) / 11) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 11} : Finset ℕ))) ×ˢ ((insert 7 ({3, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11), (3, 7), (7, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 7 ({3, 11} : Finset ℕ)) (w20Kappa 19 ({7} : Finset ℕ)) = ((416 : ℚ) / 231) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 7 ({3, 11} : Finset ℕ)) 19 = ((1 : ℚ) / 11) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 11} : Finset ℕ))) ×ˢ ((insert 7 ({3, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 7), (7, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 7 ({3, 11} : Finset ℕ)) (w20Kappa 23 ({7} : Finset ℕ)) = ((416 : ℚ) / 231) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 7 ({3, 11} : Finset ℕ)) 23 = ((10 : ℚ) / 231) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 11} : Finset ℕ))) ×ˢ ((insert 7 ({3, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (7, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((1280 : ℚ) / 693)) + (51 : ℚ) / (2079 : ℚ) ≤
        ∑ s ∈ ({17, 19, 23} : Finset ℕ), (s : ℚ) * (((1280 : ℚ) / 693) - (w20Fprod (insert 7 ({3, 11} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 11} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (C := ({7} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 7 ({3, 11} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 11} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 3 else if p = 11 then 1 else if p = 13 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 13
        omega
      · show 3 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 3 ^ D'.factorization 3 * 11 ^ D'.factorization 11 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 11 = 13 * 3 ^ D'.factorization 3 := by
          unfold w8Cofactor
          rw [hexpD 11 (haqD 11 (by decide))]
          nth_rewrite 1 [hDeq]
          nth_rewrite 1 [hDeqD']
          rw [show 13 * (3 ^ D'.factorization 3 * 11 ^ D'.factorization 11) =
              11 ^ D'.factorization 11 * (13 * 3 ^ D'.factorization 3) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 11 by norm_num))
        have hbD' : 11 ∣ D' := (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
        have hresb : 12 * 11 ≤ w8Cofactor D 11 :=
          hres 11 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right hbD' 13)
        rw [hcof] at hresb
        have hpow : 13 * 3 ^ D'.factorization 3 ≤ 13 * 3 ^ (3 - 1) :=
          Nat.mul_le_mul_left 13 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at hpow hresb
        omega
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((2240 : ℚ) / 1287) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 3 else if p = 11 then 1 else if p = 13 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 13 ({3, 11} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 3 else if p = 11 then 1 else if p = 13 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((2240 : ℚ) / 1287) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 3861 ≤ D := by
      have hprodle : (∏ p ∈ (insert 13 ({3, 11} : Finset ℕ)), p ^ (fun p => if p = 3 then 3 else if p = 11 then 1 else if p = 13 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 13 ({3, 11} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 13 ({3, 11} : Finset ℕ)), p ^ (fun p => if p = 3 then 3 else if p = 11 then 1 else if p = 13 then 1 else 1) p) = 3861 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 2028 ≤ D := by
        have hED0 : w8Cofactor D 13 * 13 ^ D.factorization 13 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 13)
        have hres0 : 12 * 13 ≤ w8Cofactor D 13 :=
          hres 13 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 13 ^ 1 ≤ 13 ^ D.factorization 13 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 13 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 13) * 13 ^ 1 ≤ w8Cofactor D 13 * 13 ^ D.factorization 13 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 2028 = (12 * 13) * 13 ^ 1 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 13 * 13 ≤ D := by
        have hresq : 12 * 13 ≤ D' := by
          have h1 := hres 13 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 13 * 13 = 13 * (12 * 13) := by ring
          _ ≤ 13 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({13} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({17, 19, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({17, 19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({17, 19, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({17, 19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17, 19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17, 19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 13)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({17, 19, 23} : Finset ℕ) ⊆ (∏ r ∈ ({17, 19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17, 19, 23} : Finset ℕ), r) = 7429 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 13 ({3, 11} : Finset ℕ)) (w20Kappa 17 ({13} : Finset ℕ)) = ((56 : ℚ) / 33) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 13 ({3, 11} : Finset ℕ)) 17 = ((9 : ℚ) / 143) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 11} : Finset ℕ))) ×ˢ ((insert 13 ({3, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11), (3, 13), (11, 13)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 13 ({3, 11} : Finset ℕ)) (w20Kappa 19 ({13} : Finset ℕ)) = ((56 : ℚ) / 33) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 13 ({3, 11} : Finset ℕ)) 19 = ((9 : ℚ) / 143) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 11} : Finset ℕ))) ×ˢ ((insert 13 ({3, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11), (3, 13), (11, 13)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 13 ({3, 11} : Finset ℕ)) (w20Kappa 23 ({13} : Finset ℕ)) = ((56 : ℚ) / 33) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 13 ({3, 11} : Finset ℕ)) 23 = ((9 : ℚ) / 143) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 11} : Finset ℕ))) ×ˢ ((insert 13 ({3, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11), (3, 13), (11, 13)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((2240 : ℚ) / 1287)) + (51 : ℚ) / (3861 : ℚ) ≤
        ∑ s ∈ ({17, 19, 23} : Finset ℕ), (s : ℚ) * (((2240 : ℚ) / 1287) - (w20Fprod (insert 13 ({3, 11} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 11} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (C := ({13} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 13 ({3, 11} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 11} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 29
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((520 : ℚ) / 319) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({3, 11} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((520 : ℚ) / 319) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 10092 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({3, 11} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({3, 11} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({3, 11} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 11 then 1 else if p = 29 then 1 else 1) p) = 2871 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 10092 ≤ D := by
        have hED0 : w8Cofactor D 29 * 29 ^ D.factorization 29 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 29)
        have hres0 : 12 * 29 ≤ w8Cofactor D 29 :=
          hres 29 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 29 ^ 1 ≤ 29 ^ D.factorization 29 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 29 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 29) * 29 ^ 1 ≤ w8Cofactor D 29 * 29 ^ D.factorization 29 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 10092 = (12 * 29) * 29 ^ 1 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 29 * 29 ≤ D := by
        have hresq : 12 * 29 ≤ D' := by
          have h1 := hres 29 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 29 * 29 = 29 * (12 * 29) := by ring
          _ ≤ 29 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({29} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({17, 19, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({17, 19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({17, 19, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({17, 19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({17, 19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({17, 19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({17, 19, 23} : Finset ℕ) ⊆ (∏ r ∈ ({17, 19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({17, 19, 23} : Finset ℕ), r) = 7429 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({3, 11} : Finset ℕ)) (w20Kappa 17 ({29} : Finset ℕ)) = ((52 : ℚ) / 33) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({3, 11} : Finset ℕ)) 17 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 11} : Finset ℕ))) ×ˢ ((insert 29 ({3, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 29 ({3, 11} : Finset ℕ)) (w20Kappa 19 ({29} : Finset ℕ)) = ((52 : ℚ) / 33) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 29 ({3, 11} : Finset ℕ)) 19 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 11} : Finset ℕ))) ×ˢ ((insert 29 ({3, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 29 ({3, 11} : Finset ℕ)) (w20Kappa 23 ({29} : Finset ℕ)) = ((52 : ℚ) / 33) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 29 ({3, 11} : Finset ℕ)) 23 = ((1 : ℚ) / 33) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 11} : Finset ℕ))) ×ˢ ((insert 29 ({3, 11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((520 : ℚ) / 319)) + (51 : ℚ) / (10092 : ℚ) ≤
        ∑ s ∈ ({17, 19, 23} : Finset ℕ), (s : ℚ) * (((520 : ℚ) / 319) - (w20Fprod (insert 29 ({3, 11} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 11} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (C := ({29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({3, 11} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 11} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_8_b1 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({3, 17, 19, 23} : Finset ℕ)) (hb3 : D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hqD' : ¬ q ∣ D' := fun h => hqM (dvd_trans h hD'dvdMc)
  have hvq1 : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
    intro s hs
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 17, 19, 23} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqPV : q ∉ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsB] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hcofDq : w8Cofactor D q = D' := by
    unfold w8Cofactor
    rw [hvq1, pow_one, hDeq]
    exact Nat.mul_div_cancel_left D' hq.pos
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 5
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((13824 : ℚ) / 7429) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({3, 17, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((13824 : ℚ) / 7429) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 111435 ≤ D := by
      have hprodle : (∏ p ∈ (insert 5 ({3, 17, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 5 ({3, 17, 19, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 5 ({3, 17, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 111435 := by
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
      have h12q : 12 * 5 * 5 ≤ D := by
        have hresq : 12 * 5 ≤ D' := by
          have h1 := hres 5 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 5 * 5 = 5 * (12 * 5) := by ring
          _ ≤ 5 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({3, 5} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
      · omega
    have hmissD' : ∀ r ∈ ({11} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 5)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11} : Finset ℕ) ⊆ (∏ r ∈ ({11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11} : Finset ℕ), r) = 11 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 5 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa 11 ({3, 5} : Finset ℕ)) = ((8 : ℚ) / 5) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 5 ({3, 17, 19, 23} : Finset ℕ)) 11 = ((1 : ℚ) / 15) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3, 17, 19, 23} : Finset ℕ))) ×ˢ ((insert 5 ({3, 17, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = {(3, 5)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((13824 : ℚ) / 7429)) + (51 : ℚ) / (111435 : ℚ) ≤
        ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((13824 : ℚ) / 7429) - (w20Fprod (insert 5 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)) - w20Cross2 (insert 5 ({3, 17, 19, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (C := ({3, 5} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 5 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)) - w20Cross2 (insert 5 ({3, 17, 19, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 7
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((92160 : ℚ) / 52003) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 7 ({3, 17, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((92160 : ℚ) / 52003) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 156009 ≤ D := by
      have hprodle : (∏ p ∈ (insert 7 ({3, 17, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 7 ({3, 17, 19, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 7 ({3, 17, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 156009 := by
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
      have h12q : 12 * 7 * 7 ≤ D := by
        have hresq : 12 * 7 ≤ D' := by
          have h1 := hres 7 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 7 * 7 = 7 * (12 * 7) := by ring
          _ ≤ 7 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({3, 7} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
      · omega
    have hmissD' : ∀ r ∈ ({11} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 7)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11} : Finset ℕ) ⊆ (∏ r ∈ ({11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11} : Finset ℕ), r) = 11 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 7 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa 11 ({3, 7} : Finset ℕ)) = ((32 : ℚ) / 21) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 7 ({3, 17, 19, 23} : Finset ℕ)) 11 = ((1 : ℚ) / 21) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 17, 19, 23} : Finset ℕ))) ×ˢ ((insert 7 ({3, 17, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = {(3, 7)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((92160 : ℚ) / 52003)) + (51 : ℚ) / (156009 : ℚ) ≤
        ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((92160 : ℚ) / 52003) - (w20Fprod (insert 7 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 17, 19, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (C := ({3, 7} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 7 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 17, 19, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 13
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((161280 : ℚ) / 96577) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 13 ({3, 17, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((161280 : ℚ) / 96577) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 289731 ≤ D := by
      have hprodle : (∏ p ∈ (insert 13 ({3, 17, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 13 ({3, 17, 19, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 13 ({3, 17, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 289731 := by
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
      have h12q : 12 * 13 * 13 ≤ D := by
        have hresq : 12 * 13 ≤ D' := by
          have h1 := hres 13 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 13 * 13 = 13 * (12 * 13) := by ring
          _ ≤ 13 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({3, 13} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
      · omega
    have hmissD' : ∀ r ∈ ({11} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 13)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11} : Finset ℕ) ⊆ (∏ r ∈ ({11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11} : Finset ℕ), r) = 11 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 13 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa 11 ({3, 13} : Finset ℕ)) = ((4 : ℚ) / 3) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 13 ({3, 17, 19, 23} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 17, 19, 23} : Finset ℕ))) ×ˢ ((insert 13 ({3, 17, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((161280 : ℚ) / 96577)) + (51 : ℚ) / (289731 : ℚ) ≤
        ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((161280 : ℚ) / 96577) - (w20Fprod (insert 13 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 17, 19, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (C := ({3, 13} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 13 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 17, 19, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 29
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((345600 : ℚ) / 215441) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({3, 17, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((345600 : ℚ) / 215441) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 646323 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({3, 17, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({3, 17, 19, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({3, 17, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p) = 646323 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 10092 ≤ D := by
        have hED0 : w8Cofactor D 29 * 29 ^ D.factorization 29 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 29)
        have hres0 : 12 * 29 ≤ w8Cofactor D 29 :=
          hres 29 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 29 ^ 1 ≤ 29 ^ D.factorization 29 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 29 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 29) * 29 ^ 1 ≤ w8Cofactor D 29 * 29 ^ D.factorization 29 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 10092 = (12 * 29) * 29 ^ 1 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 29 * 29 ≤ D := by
        have hresq : 12 * 29 ≤ D' := by
          have h1 := hres 29 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 29 * 29 = 29 * (12 * 29) := by ring
          _ ≤ 29 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({3, 29} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
      · omega
    have hmissD' : ∀ r ∈ ({11} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11} : Finset ℕ) ⊆ (∏ r ∈ ({11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11} : Finset ℕ), r) = 11 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa 11 ({3, 29} : Finset ℕ)) = ((4 : ℚ) / 3) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({3, 17, 19, 23} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 17, 19, 23} : Finset ℕ))) ×ˢ ((insert 29 ({3, 17, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((345600 : ℚ) / 215441)) + (51 : ℚ) / (646323 : ℚ) ≤
        ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((345600 : ℚ) / 215441) - (w20Fprod (insert 29 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 17, 19, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (C := ({3, 29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 17, 19, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_8_b2 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({3, 17, 19, 23} : Finset ℕ)) (hb3 : ¬ D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hqD' : ¬ q ∣ D' := fun h => hqM (dvd_trans h hD'dvdMc)
  have hvq1 : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
    intro s hs
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 17, 19, 23} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqPV : q ∉ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsB] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hcofDq : w8Cofactor D q = D' := by
    unfold w8Cofactor
    rw [hvq1, pow_one, hDeq]
    exact Nat.mul_div_cancel_left D' hq.pos
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 5 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 5
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((14976 : ℚ) / 7429) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 5 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({3, 17, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 5 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((14976 : ℚ) / 7429) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    exfalso
    have hIlt : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 (by omega)
    linarith [ht, hIlt]
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 7
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((99840 : ℚ) / 52003) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 7 ({3, 17, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((99840 : ℚ) / 52003) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 468027 ≤ D := by
      have hprodle : (∏ p ∈ (insert 7 ({3, 17, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 7 ({3, 17, 19, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 7 ({3, 17, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 468027 := by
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
      have h12q : 12 * 7 * 7 ≤ D := by
        have hresq : 12 * 7 ≤ D' := by
          have h1 := hres 7 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 7 * 7 = 7 * (12 * 7) := by ring
          _ ≤ 7 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({7} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({11} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 7)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11} : Finset ℕ) ⊆ (∏ r ∈ ({11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11} : Finset ℕ), r) = 11 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 7 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa 11 ({7} : Finset ℕ)) = ((104 : ℚ) / 63) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 7 ({3, 17, 19, 23} : Finset ℕ)) 11 = ((1 : ℚ) / 21) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 17, 19, 23} : Finset ℕ))) ×ˢ ((insert 7 ({3, 17, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = {(3, 7)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((99840 : ℚ) / 52003)) + (51 : ℚ) / (468027 : ℚ) ≤
        ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((99840 : ℚ) / 52003) - (w20Fprod (insert 7 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 17, 19, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (C := ({7} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 7 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 17, 19, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 13
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((13440 : ℚ) / 7429) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 13 ({3, 17, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((13440 : ℚ) / 7429) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 869193 ≤ D := by
      have hprodle : (∏ p ∈ (insert 13 ({3, 17, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 13 ({3, 17, 19, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 13 ({3, 17, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 869193 := by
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
      have h12q : 12 * 13 * 13 ≤ D := by
        have hresq : 12 * 13 ≤ D' := by
          have h1 := hres 13 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 13 * 13 = 13 * (12 * 13) := by ring
          _ ≤ 13 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({13} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({11} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 13)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11} : Finset ℕ) ⊆ (∏ r ∈ ({11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11} : Finset ℕ), r) = 11 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 13 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa 11 ({13} : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 13 ({3, 17, 19, 23} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 17, 19, 23} : Finset ℕ))) ×ˢ ((insert 13 ({3, 17, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((13440 : ℚ) / 7429)) + (51 : ℚ) / (869193 : ℚ) ≤
        ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((13440 : ℚ) / 7429) - (w20Fprod (insert 13 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 17, 19, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (C := ({13} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 13 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 17, 19, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 29
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((374400 : ℚ) / 215441) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({3, 17, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((374400 : ℚ) / 215441) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 1938969 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({3, 17, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({3, 17, 19, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({3, 17, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p) = 1938969 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 10092 ≤ D := by
        have hED0 : w8Cofactor D 29 * 29 ^ D.factorization 29 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 29)
        have hres0 : 12 * 29 ≤ w8Cofactor D 29 :=
          hres 29 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 29 ^ 1 ≤ 29 ^ D.factorization 29 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 29 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 29) * 29 ^ 1 ≤ w8Cofactor D 29 * 29 ^ D.factorization 29 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 10092 = (12 * 29) * 29 ^ 1 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 29 * 29 ≤ D := by
        have hresq : 12 * 29 ≤ D' := by
          have h1 := hres 29 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 29 * 29 = 29 * (12 * 29) := by ring
          _ ≤ 29 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({29} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({11} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11} : Finset ℕ) ⊆ (∏ r ∈ ({11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11} : Finset ℕ), r) = 11 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa 11 ({29} : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({3, 17, 19, 23} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 17, 19, 23} : Finset ℕ))) ×ˢ ((insert 29 ({3, 17, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((374400 : ℚ) / 215441)) + (51 : ℚ) / (1938969 : ℚ) ≤
        ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((374400 : ℚ) / 215441) - (w20Fprod (insert 29 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 17, 19, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (C := ({29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({3, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 17, 19, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_9_b1 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({3, 17, 19} : Finset ℕ)) (hb3 : D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hqD' : ¬ q ∣ D' := fun h => hqM (dvd_trans h hD'dvdMc)
  have hvq1 : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
    intro s hs
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 17, 19} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqPV : q ∉ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsB] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hcofDq : w8Cofactor D q = D' := by
    unfold w8Cofactor
    rw [hvq1, pow_one, hDeq]
    exact Nat.mul_div_cancel_left D' hq.pos
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 5
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((576 : ℚ) / 323) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({3, 17, 19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((576 : ℚ) / 323) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 4845 ≤ D := by
      have hprodle : (∏ p ∈ (insert 5 ({3, 17, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 5 ({3, 17, 19} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 5 ({3, 17, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) = 4845 := by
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
      have h12q : 12 * 5 * 5 ≤ D := by
        have hresq : 12 * 5 ≤ D' := by
          have h1 := hres 5 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 5 * 5 = 5 * (12 * 5) := by ring
          _ ≤ 5 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({3, 5} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
      · omega
    have hmissD' : ∀ r ∈ ({11, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 5)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11, 23, 253} : Finset ℕ) ⊆ (∏ r ∈ ({11, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 23} : Finset ℕ), r) = 253 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 5 ({3, 17, 19} : Finset ℕ)) (w20Kappa 11 ({3, 5} : Finset ℕ)) = ((8 : ℚ) / 5) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 5 ({3, 17, 19} : Finset ℕ)) 11 = ((1 : ℚ) / 15) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3, 17, 19} : Finset ℕ))) ×ˢ ((insert 5 ({3, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = {(3, 5)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 5 ({3, 17, 19} : Finset ℕ)) (w20Kappa 23 ({3, 5} : Finset ℕ)) = ((576 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 5 ({3, 17, 19} : Finset ℕ)) 23 = ((101 : ℚ) / 1615) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3, 17, 19} : Finset ℕ))) ×ˢ ((insert 5 ({3, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 17), (3, 19), (17, 19), (5, 17), (5, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 5 ({3, 17, 19} : Finset ℕ)) (w20Kappa 253 ({3, 5} : Finset ℕ)) = ((576 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 5 ({3, 17, 19} : Finset ℕ)) 253 = ((1 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3, 17, 19} : Finset ℕ))) ×ˢ ((insert 5 ({3, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 253 ≤ x.1 * x.2 ∧ x.1 < 253 ∧ x.2 < 253) = {(17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((576 : ℚ) / 323)) + (51 : ℚ) / (4845 : ℚ) ≤
        ∑ s ∈ ({11, 23, 253} : Finset ℕ), (s : ℚ) * (((576 : ℚ) / 323) - (w20Fprod (insert 5 ({3, 17, 19} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)) - w20Cross2 (insert 5 ({3, 17, 19} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (C := ({3, 5} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 5 ({3, 17, 19} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)) - w20Cross2 (insert 5 ({3, 17, 19} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 7
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((3840 : ℚ) / 2261) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 7 ({3, 17, 19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((3840 : ℚ) / 2261) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 6783 ≤ D := by
      have hprodle : (∏ p ∈ (insert 7 ({3, 17, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 7 ({3, 17, 19} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 7 ({3, 17, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) = 6783 := by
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
      have h12q : 12 * 7 * 7 ≤ D := by
        have hresq : 12 * 7 ≤ D' := by
          have h1 := hres 7 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 7 * 7 = 7 * (12 * 7) := by ring
          _ ≤ 7 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({3, 7} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
      · omega
    have hmissD' : ∀ r ∈ ({11, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 7)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11, 23, 253} : Finset ℕ) ⊆ (∏ r ∈ ({11, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 23} : Finset ℕ), r) = 253 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 7 ({3, 17, 19} : Finset ℕ)) (w20Kappa 11 ({3, 7} : Finset ℕ)) = ((32 : ℚ) / 21) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 7 ({3, 17, 19} : Finset ℕ)) 11 = ((1 : ℚ) / 21) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 17, 19} : Finset ℕ))) ×ˢ ((insert 7 ({3, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = {(3, 7)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 7 ({3, 17, 19} : Finset ℕ)) (w20Kappa 23 ({3, 7} : Finset ℕ)) = ((3840 : ℚ) / 2261) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 7 ({3, 17, 19} : Finset ℕ)) 23 = ((127 : ℚ) / 2261) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 17, 19} : Finset ℕ))) ×ˢ ((insert 7 ({3, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 17), (3, 19), (17, 19), (7, 17), (7, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 7 ({3, 17, 19} : Finset ℕ)) (w20Kappa 253 ({3, 7} : Finset ℕ)) = ((3840 : ℚ) / 2261) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 7 ({3, 17, 19} : Finset ℕ)) 253 = ((1 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 17, 19} : Finset ℕ))) ×ˢ ((insert 7 ({3, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 253 ≤ x.1 * x.2 ∧ x.1 < 253 ∧ x.2 < 253) = {(17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((3840 : ℚ) / 2261)) + (51 : ℚ) / (6783 : ℚ) ≤
        ∑ s ∈ ({11, 23, 253} : Finset ℕ), (s : ℚ) * (((3840 : ℚ) / 2261) - (w20Fprod (insert 7 ({3, 17, 19} : Finset ℕ)) (w20Kappa s ({3, 7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 17, 19} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (C := ({3, 7} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 7 ({3, 17, 19} : Finset ℕ)) (w20Kappa s ({3, 7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 17, 19} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 13
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((6720 : ℚ) / 4199) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 13 ({3, 17, 19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((6720 : ℚ) / 4199) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 12597 ≤ D := by
      have hprodle : (∏ p ∈ (insert 13 ({3, 17, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 13 ({3, 17, 19} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 13 ({3, 17, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) = 12597 := by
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
      have h12q : 12 * 13 * 13 ≤ D := by
        have hresq : 12 * 13 ≤ D' := by
          have h1 := hres 13 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 13 * 13 = 13 * (12 * 13) := by ring
          _ ≤ 13 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({3, 13} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
      · omega
    have hmissD' : ∀ r ∈ ({11, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 13)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11, 23, 253} : Finset ℕ) ⊆ (∏ r ∈ ({11, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 23} : Finset ℕ), r) = 253 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 13 ({3, 17, 19} : Finset ℕ)) (w20Kappa 11 ({3, 13} : Finset ℕ)) = ((4 : ℚ) / 3) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 13 ({3, 17, 19} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 17, 19} : Finset ℕ))) ×ˢ ((insert 13 ({3, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 13 ({3, 17, 19} : Finset ℕ)) (w20Kappa 23 ({3, 13} : Finset ℕ)) = ((6720 : ℚ) / 4199) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 13 ({3, 17, 19} : Finset ℕ)) 23 = ((938 : ℚ) / 12597) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 17, 19} : Finset ℕ))) ×ˢ ((insert 13 ({3, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 17), (3, 19), (3, 13), (17, 19), (13, 17), (13, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 13 ({3, 17, 19} : Finset ℕ)) (w20Kappa 253 ({3, 13} : Finset ℕ)) = ((6720 : ℚ) / 4199) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 13 ({3, 17, 19} : Finset ℕ)) 253 = ((1 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 17, 19} : Finset ℕ))) ×ˢ ((insert 13 ({3, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 253 ≤ x.1 * x.2 ∧ x.1 < 253 ∧ x.2 < 253) = {(17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((6720 : ℚ) / 4199)) + (51 : ℚ) / (12597 : ℚ) ≤
        ∑ s ∈ ({11, 23, 253} : Finset ℕ), (s : ℚ) * (((6720 : ℚ) / 4199) - (w20Fprod (insert 13 ({3, 17, 19} : Finset ℕ)) (w20Kappa s ({3, 13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 17, 19} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (C := ({3, 13} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 13 ({3, 17, 19} : Finset ℕ)) (w20Kappa s ({3, 13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 17, 19} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 29
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((14400 : ℚ) / 9367) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({3, 17, 19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((14400 : ℚ) / 9367) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 28101 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({3, 17, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({3, 17, 19} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({3, 17, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) p) = 28101 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 10092 ≤ D := by
        have hED0 : w8Cofactor D 29 * 29 ^ D.factorization 29 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 29)
        have hres0 : 12 * 29 ≤ w8Cofactor D 29 :=
          hres 29 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 29 ^ 1 ≤ 29 ^ D.factorization 29 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 29 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 29) * 29 ^ 1 ≤ w8Cofactor D 29 * 29 ^ D.factorization 29 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 10092 = (12 * 29) * 29 ^ 1 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 29 * 29 ≤ D := by
        have hresq : 12 * 29 ≤ D' := by
          have h1 := hres 29 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 29 * 29 = 29 * (12 * 29) := by ring
          _ ≤ 29 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({3, 29} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
      · omega
    have hmissD' : ∀ r ∈ ({11, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11, 23, 253} : Finset ℕ) ⊆ (∏ r ∈ ({11, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 23} : Finset ℕ), r) = 253 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({3, 17, 19} : Finset ℕ)) (w20Kappa 11 ({3, 29} : Finset ℕ)) = ((4 : ℚ) / 3) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({3, 17, 19} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 17, 19} : Finset ℕ))) ×ˢ ((insert 29 ({3, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 29 ({3, 17, 19} : Finset ℕ)) (w20Kappa 23 ({3, 29} : Finset ℕ)) = ((480 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 29 ({3, 17, 19} : Finset ℕ)) 23 = ((13 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 17, 19} : Finset ℕ))) ×ˢ ((insert 29 ({3, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 17), (3, 19), (17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 29 ({3, 17, 19} : Finset ℕ)) (w20Kappa 253 ({3, 29} : Finset ℕ)) = ((14400 : ℚ) / 9367) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 29 ({3, 17, 19} : Finset ℕ)) 253 = ((65 : ℚ) / 9367) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 17, 19} : Finset ℕ))) ×ˢ ((insert 29 ({3, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 253 ≤ x.1 * x.2 ∧ x.1 < 253 ∧ x.2 < 253) = {(17, 19), (17, 29), (19, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((14400 : ℚ) / 9367)) + (51 : ℚ) / (28101 : ℚ) ≤
        ∑ s ∈ ({11, 23, 253} : Finset ℕ), (s : ℚ) * (((14400 : ℚ) / 9367) - (w20Fprod (insert 29 ({3, 17, 19} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 17, 19} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (C := ({3, 29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({3, 17, 19} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 17, 19} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_9_b2 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({3, 17, 19} : Finset ℕ)) (hb3 : ¬ D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hqD' : ¬ q ∣ D' := fun h => hqM (dvd_trans h hD'dvdMc)
  have hvq1 : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
    intro s hs
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 17, 19} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqPV : q ∉ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsB] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hcofDq : w8Cofactor D q = D' := by
    unfold w8Cofactor
    rw [hvq1, pow_one, hDeq]
    exact Nat.mul_div_cancel_left D' hq.pos
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 5 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 5
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((624 : ℚ) / 323) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 5 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({3, 17, 19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 5 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((624 : ℚ) / 323) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 14535 ≤ D := by
      have hprodle : (∏ p ∈ (insert 5 ({3, 17, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 5 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 5 ({3, 17, 19} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 5 ({3, 17, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 5 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) = 14535 := by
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
      have h12q : 12 * 5 * 5 ≤ D := by
        have hresq : 12 * 5 ≤ D' := by
          have h1 := hres 5 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 5 * 5 = 5 * (12 * 5) := by ring
          _ ≤ 5 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({5} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({11, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 5)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11, 23} : Finset ℕ) ⊆ (∏ r ∈ ({11, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 23} : Finset ℕ), r) = 253 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 5 ({3, 17, 19} : Finset ℕ)) (w20Kappa 11 ({5} : Finset ℕ)) = ((26 : ℚ) / 15) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 5 ({3, 17, 19} : Finset ℕ)) 11 = ((1 : ℚ) / 15) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3, 17, 19} : Finset ℕ))) ×ˢ ((insert 5 ({3, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = {(3, 5)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 5 ({3, 17, 19} : Finset ℕ)) (w20Kappa 23 ({5} : Finset ℕ)) = ((624 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 5 ({3, 17, 19} : Finset ℕ)) 23 = ((101 : ℚ) / 1615) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3, 17, 19} : Finset ℕ))) ×ˢ ((insert 5 ({3, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 17), (3, 19), (17, 19), (5, 17), (5, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((624 : ℚ) / 323)) + (51 : ℚ) / (14535 : ℚ) ≤
        ∑ s ∈ ({11, 23} : Finset ℕ), (s : ℚ) * (((624 : ℚ) / 323) - (w20Fprod (insert 5 ({3, 17, 19} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({3, 17, 19} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (C := ({5} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 5 ({3, 17, 19} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({3, 17, 19} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 7
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((4160 : ℚ) / 2261) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 7 ({3, 17, 19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((4160 : ℚ) / 2261) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 20349 ≤ D := by
      have hprodle : (∏ p ∈ (insert 7 ({3, 17, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 7 ({3, 17, 19} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 7 ({3, 17, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) = 20349 := by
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
      have h12q : 12 * 7 * 7 ≤ D := by
        have hresq : 12 * 7 ≤ D' := by
          have h1 := hres 7 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 7 * 7 = 7 * (12 * 7) := by ring
          _ ≤ 7 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({7} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({11, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 7)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11, 23} : Finset ℕ) ⊆ (∏ r ∈ ({11, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 23} : Finset ℕ), r) = 253 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 7 ({3, 17, 19} : Finset ℕ)) (w20Kappa 11 ({7} : Finset ℕ)) = ((104 : ℚ) / 63) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 7 ({3, 17, 19} : Finset ℕ)) 11 = ((1 : ℚ) / 21) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 17, 19} : Finset ℕ))) ×ˢ ((insert 7 ({3, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = {(3, 7)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 7 ({3, 17, 19} : Finset ℕ)) (w20Kappa 23 ({7} : Finset ℕ)) = ((4160 : ℚ) / 2261) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 7 ({3, 17, 19} : Finset ℕ)) 23 = ((127 : ℚ) / 2261) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 17, 19} : Finset ℕ))) ×ˢ ((insert 7 ({3, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 17), (3, 19), (17, 19), (7, 17), (7, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((4160 : ℚ) / 2261)) + (51 : ℚ) / (20349 : ℚ) ≤
        ∑ s ∈ ({11, 23} : Finset ℕ), (s : ℚ) * (((4160 : ℚ) / 2261) - (w20Fprod (insert 7 ({3, 17, 19} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 17, 19} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (C := ({7} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 7 ({3, 17, 19} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 17, 19} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 13
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((560 : ℚ) / 323) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 13 ({3, 17, 19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((560 : ℚ) / 323) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 37791 ≤ D := by
      have hprodle : (∏ p ∈ (insert 13 ({3, 17, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 13 ({3, 17, 19} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 13 ({3, 17, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) = 37791 := by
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
      have h12q : 12 * 13 * 13 ≤ D := by
        have hresq : 12 * 13 ≤ D' := by
          have h1 := hres 13 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 13 * 13 = 13 * (12 * 13) := by ring
          _ ≤ 13 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({13} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({11, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 13)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11, 23} : Finset ℕ) ⊆ (∏ r ∈ ({11, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 23} : Finset ℕ), r) = 253 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 13 ({3, 17, 19} : Finset ℕ)) (w20Kappa 11 ({13} : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 13 ({3, 17, 19} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 17, 19} : Finset ℕ))) ×ˢ ((insert 13 ({3, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 13 ({3, 17, 19} : Finset ℕ)) (w20Kappa 23 ({13} : Finset ℕ)) = ((560 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 13 ({3, 17, 19} : Finset ℕ)) 23 = ((938 : ℚ) / 12597) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 17, 19} : Finset ℕ))) ×ˢ ((insert 13 ({3, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 17), (3, 19), (3, 13), (17, 19), (13, 17), (13, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((560 : ℚ) / 323)) + (51 : ℚ) / (37791 : ℚ) ≤
        ∑ s ∈ ({11, 23} : Finset ℕ), (s : ℚ) * (((560 : ℚ) / 323) - (w20Fprod (insert 13 ({3, 17, 19} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 17, 19} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (C := ({13} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 13 ({3, 17, 19} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 17, 19} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 29
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((15600 : ℚ) / 9367) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({3, 17, 19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((15600 : ℚ) / 9367) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 84303 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({3, 17, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({3, 17, 19} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({3, 17, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) p) = 84303 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 10092 ≤ D := by
        have hED0 : w8Cofactor D 29 * 29 ^ D.factorization 29 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 29)
        have hres0 : 12 * 29 ≤ w8Cofactor D 29 :=
          hres 29 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 29 ^ 1 ≤ 29 ^ D.factorization 29 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 29 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 29) * 29 ^ 1 ≤ w8Cofactor D 29 * 29 ^ D.factorization 29 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 10092 = (12 * 29) * 29 ^ 1 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 29 * 29 ≤ D := by
        have hresq : 12 * 29 ≤ D' := by
          have h1 := hres 29 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 29 * 29 = 29 * (12 * 29) := by ring
          _ ≤ 29 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({29} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({11, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11, 23} : Finset ℕ) ⊆ (∏ r ∈ ({11, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 23} : Finset ℕ), r) = 253 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({3, 17, 19} : Finset ℕ)) (w20Kappa 11 ({29} : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({3, 17, 19} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 17, 19} : Finset ℕ))) ×ˢ ((insert 29 ({3, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 29 ({3, 17, 19} : Finset ℕ)) (w20Kappa 23 ({29} : Finset ℕ)) = ((520 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 29 ({3, 17, 19} : Finset ℕ)) 23 = ((13 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 17, 19} : Finset ℕ))) ×ˢ ((insert 29 ({3, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 17), (3, 19), (17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((15600 : ℚ) / 9367)) + (51 : ℚ) / (84303 : ℚ) ≤
        ∑ s ∈ ({11, 23} : Finset ℕ), (s : ℚ) * (((15600 : ℚ) / 9367) - (w20Fprod (insert 29 ({3, 17, 19} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 17, 19} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (C := ({29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({3, 17, 19} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 17, 19} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_10_b1 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({3, 17, 23} : Finset ℕ)) (hb3 : D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hqD' : ¬ q ∣ D' := fun h => hqM (dvd_trans h hD'dvdMc)
  have hvq1 : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
    intro s hs
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 17, 23} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqPV : q ∉ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsB] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hcofDq : w8Cofactor D q = D' := by
    unfold w8Cofactor
    rw [hvq1, pow_one, hDeq]
    exact Nat.mul_div_cancel_left D' hq.pos
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 5
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((3456 : ℚ) / 1955) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({3, 17, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((3456 : ℚ) / 1955) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 6348 ≤ D := by
      have hprodle : (∏ p ∈ (insert 5 ({3, 17, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 5 ({3, 17, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 5 ({3, 17, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) = 5865 := by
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
      have h12q : 12 * 5 * 5 ≤ D := by
        have hresq : 12 * 5 ≤ D' := by
          have h1 := hres 5 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 5 * 5 = 5 * (12 * 5) := by ring
          _ ≤ 5 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({3, 5} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
      · omega
    have hmissD' : ∀ r ∈ ({11, 19} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11, 19} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 5)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11, 19, 209} : Finset ℕ) ⊆ (∏ r ∈ ({11, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 19} : Finset ℕ), r) = 209 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 5 ({3, 17, 23} : Finset ℕ)) (w20Kappa 11 ({3, 5} : Finset ℕ)) = ((8 : ℚ) / 5) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 5 ({3, 17, 23} : Finset ℕ)) 11 = ((1 : ℚ) / 15) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3, 17, 23} : Finset ℕ))) ×ˢ ((insert 5 ({3, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = {(3, 5)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 5 ({3, 17, 23} : Finset ℕ)) (w20Kappa 19 ({3, 5} : Finset ℕ)) = ((144 : ℚ) / 85) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 5 ({3, 17, 23} : Finset ℕ)) 19 = ((8 : ℚ) / 255) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3, 17, 23} : Finset ℕ))) ×ˢ ((insert 5 ({3, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 17), (5, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 5 ({3, 17, 23} : Finset ℕ)) (w20Kappa 209 ({3, 5} : Finset ℕ)) = ((3456 : ℚ) / 1955) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 5 ({3, 17, 23} : Finset ℕ)) 209 = ((1 : ℚ) / 391) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3, 17, 23} : Finset ℕ))) ×ˢ ((insert 5 ({3, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 209 ≤ x.1 * x.2 ∧ x.1 < 209 ∧ x.2 < 209) = {(17, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((3456 : ℚ) / 1955)) + (51 : ℚ) / (6348 : ℚ) ≤
        ∑ s ∈ ({11, 19, 209} : Finset ℕ), (s : ℚ) * (((3456 : ℚ) / 1955) - (w20Fprod (insert 5 ({3, 17, 23} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)) - w20Cross2 (insert 5 ({3, 17, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (C := ({3, 5} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 5 ({3, 17, 23} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)) - w20Cross2 (insert 5 ({3, 17, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 7
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((4608 : ℚ) / 2737) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 7 ({3, 17, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((4608 : ℚ) / 2737) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 8211 ≤ D := by
      have hprodle : (∏ p ∈ (insert 7 ({3, 17, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 7 ({3, 17, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 7 ({3, 17, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) = 8211 := by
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
      have h12q : 12 * 7 * 7 ≤ D := by
        have hresq : 12 * 7 ≤ D' := by
          have h1 := hres 7 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 7 * 7 = 7 * (12 * 7) := by ring
          _ ≤ 7 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({3, 7} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
      · omega
    have hmissD' : ∀ r ∈ ({11, 19} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11, 19} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 7)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11, 19, 209} : Finset ℕ) ⊆ (∏ r ∈ ({11, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 19} : Finset ℕ), r) = 209 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 7 ({3, 17, 23} : Finset ℕ)) (w20Kappa 11 ({3, 7} : Finset ℕ)) = ((32 : ℚ) / 21) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 7 ({3, 17, 23} : Finset ℕ)) 11 = ((1 : ℚ) / 21) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 17, 23} : Finset ℕ))) ×ˢ ((insert 7 ({3, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = {(3, 7)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 7 ({3, 17, 23} : Finset ℕ)) (w20Kappa 19 ({3, 7} : Finset ℕ)) = ((192 : ℚ) / 119) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 7 ({3, 17, 23} : Finset ℕ)) 19 = ((9 : ℚ) / 119) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 17, 23} : Finset ℕ))) ×ˢ ((insert 7 ({3, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 17), (3, 7), (7, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 7 ({3, 17, 23} : Finset ℕ)) (w20Kappa 209 ({3, 7} : Finset ℕ)) = ((4608 : ℚ) / 2737) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 7 ({3, 17, 23} : Finset ℕ)) 209 = ((1 : ℚ) / 391) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 17, 23} : Finset ℕ))) ×ˢ ((insert 7 ({3, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 209 ≤ x.1 * x.2 ∧ x.1 < 209 ∧ x.2 < 209) = {(17, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((4608 : ℚ) / 2737)) + (51 : ℚ) / (8211 : ℚ) ≤
        ∑ s ∈ ({11, 19, 209} : Finset ℕ), (s : ℚ) * (((4608 : ℚ) / 2737) - (w20Fprod (insert 7 ({3, 17, 23} : Finset ℕ)) (w20Kappa s ({3, 7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 17, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (C := ({3, 7} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 7 ({3, 17, 23} : Finset ℕ)) (w20Kappa s ({3, 7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 17, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 13
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((8064 : ℚ) / 5083) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 13 ({3, 17, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((8064 : ℚ) / 5083) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 15249 ≤ D := by
      have hprodle : (∏ p ∈ (insert 13 ({3, 17, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 13 ({3, 17, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 13 ({3, 17, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) = 15249 := by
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
      have h12q : 12 * 13 * 13 ≤ D := by
        have hresq : 12 * 13 ≤ D' := by
          have h1 := hres 13 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 13 * 13 = 13 * (12 * 13) := by ring
          _ ≤ 13 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({3, 13} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
      · omega
    have hmissD' : ∀ r ∈ ({11, 19} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11, 19} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 13)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11, 19, 209} : Finset ℕ) ⊆ (∏ r ∈ ({11, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 19} : Finset ℕ), r) = 209 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 13 ({3, 17, 23} : Finset ℕ)) (w20Kappa 11 ({3, 13} : Finset ℕ)) = ((4 : ℚ) / 3) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 13 ({3, 17, 23} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 17, 23} : Finset ℕ))) ×ˢ ((insert 13 ({3, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 13 ({3, 17, 23} : Finset ℕ)) (w20Kappa 19 ({3, 13} : Finset ℕ)) = ((336 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 13 ({3, 17, 23} : Finset ℕ)) 19 = ((11 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 17, 23} : Finset ℕ))) ×ˢ ((insert 13 ({3, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 17), (3, 13), (13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 13 ({3, 17, 23} : Finset ℕ)) (w20Kappa 209 ({3, 13} : Finset ℕ)) = ((8064 : ℚ) / 5083) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 13 ({3, 17, 23} : Finset ℕ)) 209 = ((53 : ℚ) / 5083) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 17, 23} : Finset ℕ))) ×ˢ ((insert 13 ({3, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 209 ≤ x.1 * x.2 ∧ x.1 < 209 ∧ x.2 < 209) = {(17, 23), (13, 17), (13, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((8064 : ℚ) / 5083)) + (51 : ℚ) / (15249 : ℚ) ≤
        ∑ s ∈ ({11, 19, 209} : Finset ℕ), (s : ℚ) * (((8064 : ℚ) / 5083) - (w20Fprod (insert 13 ({3, 17, 23} : Finset ℕ)) (w20Kappa s ({3, 13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 17, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (C := ({3, 13} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 13 ({3, 17, 23} : Finset ℕ)) (w20Kappa s ({3, 13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 17, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 29
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((17280 : ℚ) / 11339) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({3, 17, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((17280 : ℚ) / 11339) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 34017 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({3, 17, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({3, 17, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({3, 17, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 17 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p) = 34017 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 10092 ≤ D := by
        have hED0 : w8Cofactor D 29 * 29 ^ D.factorization 29 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 29)
        have hres0 : 12 * 29 ≤ w8Cofactor D 29 :=
          hres 29 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 29 ^ 1 ≤ 29 ^ D.factorization 29 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 29 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 29) * 29 ^ 1 ≤ w8Cofactor D 29 * 29 ^ D.factorization 29 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 10092 = (12 * 29) * 29 ^ 1 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 29 * 29 ≤ D := by
        have hresq : 12 * 29 ≤ D' := by
          have h1 := hres 29 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 29 * 29 = 29 * (12 * 29) := by ring
          _ ≤ 29 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({3, 29} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
      · omega
    have hmissD' : ∀ r ∈ ({11, 19} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11, 19} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11, 19, 209} : Finset ℕ) ⊆ (∏ r ∈ ({11, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 19} : Finset ℕ), r) = 209 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({3, 17, 23} : Finset ℕ)) (w20Kappa 11 ({3, 29} : Finset ℕ)) = ((4 : ℚ) / 3) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({3, 17, 23} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 17, 23} : Finset ℕ))) ×ˢ ((insert 29 ({3, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 29 ({3, 17, 23} : Finset ℕ)) (w20Kappa 19 ({3, 29} : Finset ℕ)) = ((24 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 29 ({3, 17, 23} : Finset ℕ)) 19 = ((1 : ℚ) / 51) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 17, 23} : Finset ℕ))) ×ˢ ((insert 29 ({3, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 29 ({3, 17, 23} : Finset ℕ)) (w20Kappa 209 ({3, 29} : Finset ℕ)) = ((17280 : ℚ) / 11339) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 29 ({3, 17, 23} : Finset ℕ)) 209 = ((3 : ℚ) / 493) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 17, 23} : Finset ℕ))) ×ˢ ((insert 29 ({3, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 209 ≤ x.1 * x.2 ∧ x.1 < 209 ∧ x.2 < 209) = {(17, 23), (17, 29), (23, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((17280 : ℚ) / 11339)) + (51 : ℚ) / (34017 : ℚ) ≤
        ∑ s ∈ ({11, 19, 209} : Finset ℕ), (s : ℚ) * (((17280 : ℚ) / 11339) - (w20Fprod (insert 29 ({3, 17, 23} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 17, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (C := ({3, 29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({3, 17, 23} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 17, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_10_b2 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({3, 17, 23} : Finset ℕ)) (hb3 : ¬ D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hqD' : ¬ q ∣ D' := fun h => hqM (dvd_trans h hD'dvdMc)
  have hvq1 : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
    intro s hs
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 17, 23} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqPV : q ∉ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsB] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hcofDq : w8Cofactor D q = D' := by
    unfold w8Cofactor
    rw [hvq1, pow_one, hDeq]
    exact Nat.mul_div_cancel_left D' hq.pos
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 5 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 5
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((3744 : ℚ) / 1955) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 5 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({3, 17, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 5 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((3744 : ℚ) / 1955) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 17595 ≤ D := by
      have hprodle : (∏ p ∈ (insert 5 ({3, 17, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 5 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 5 ({3, 17, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 5 ({3, 17, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 5 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) = 17595 := by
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
      have h12q : 12 * 5 * 5 ≤ D := by
        have hresq : 12 * 5 ≤ D' := by
          have h1 := hres 5 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 5 * 5 = 5 * (12 * 5) := by ring
          _ ≤ 5 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({5} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({11, 19} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11, 19} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 5)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11, 19} : Finset ℕ) ⊆ (∏ r ∈ ({11, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 19} : Finset ℕ), r) = 209 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 5 ({3, 17, 23} : Finset ℕ)) (w20Kappa 11 ({5} : Finset ℕ)) = ((26 : ℚ) / 15) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 5 ({3, 17, 23} : Finset ℕ)) 11 = ((1 : ℚ) / 15) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3, 17, 23} : Finset ℕ))) ×ˢ ((insert 5 ({3, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = {(3, 5)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 5 ({3, 17, 23} : Finset ℕ)) (w20Kappa 19 ({5} : Finset ℕ)) = ((156 : ℚ) / 85) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 5 ({3, 17, 23} : Finset ℕ)) 19 = ((8 : ℚ) / 255) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3, 17, 23} : Finset ℕ))) ×ˢ ((insert 5 ({3, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 17), (5, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((3744 : ℚ) / 1955)) + (51 : ℚ) / (17595 : ℚ) ≤
        ∑ s ∈ ({11, 19} : Finset ℕ), (s : ℚ) * (((3744 : ℚ) / 1955) - (w20Fprod (insert 5 ({3, 17, 23} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({3, 17, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (C := ({5} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 5 ({3, 17, 23} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({3, 17, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 7
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((4992 : ℚ) / 2737) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 7 ({3, 17, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((4992 : ℚ) / 2737) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 24633 ≤ D := by
      have hprodle : (∏ p ∈ (insert 7 ({3, 17, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 7 ({3, 17, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 7 ({3, 17, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) = 24633 := by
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
      have h12q : 12 * 7 * 7 ≤ D := by
        have hresq : 12 * 7 ≤ D' := by
          have h1 := hres 7 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 7 * 7 = 7 * (12 * 7) := by ring
          _ ≤ 7 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({7} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({11, 19} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11, 19} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 7)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11, 19} : Finset ℕ) ⊆ (∏ r ∈ ({11, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 19} : Finset ℕ), r) = 209 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 7 ({3, 17, 23} : Finset ℕ)) (w20Kappa 11 ({7} : Finset ℕ)) = ((104 : ℚ) / 63) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 7 ({3, 17, 23} : Finset ℕ)) 11 = ((1 : ℚ) / 21) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 17, 23} : Finset ℕ))) ×ˢ ((insert 7 ({3, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = {(3, 7)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 7 ({3, 17, 23} : Finset ℕ)) (w20Kappa 19 ({7} : Finset ℕ)) = ((208 : ℚ) / 119) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 7 ({3, 17, 23} : Finset ℕ)) 19 = ((9 : ℚ) / 119) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 17, 23} : Finset ℕ))) ×ˢ ((insert 7 ({3, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 17), (3, 7), (7, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((4992 : ℚ) / 2737)) + (51 : ℚ) / (24633 : ℚ) ≤
        ∑ s ∈ ({11, 19} : Finset ℕ), (s : ℚ) * (((4992 : ℚ) / 2737) - (w20Fprod (insert 7 ({3, 17, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 17, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (C := ({7} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 7 ({3, 17, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 17, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 13 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 13
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((672 : ℚ) / 391) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 13 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 13 ({3, 17, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 13 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((672 : ℚ) / 391) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 45747 ≤ D := by
      have hprodle : (∏ p ∈ (insert 13 ({3, 17, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 13 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 13 ({3, 17, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 13 ({3, 17, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 13 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) = 45747 := by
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
      have h12q : 12 * 13 * 13 ≤ D := by
        have hresq : 12 * 13 ≤ D' := by
          have h1 := hres 13 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 13 * 13 = 13 * (12 * 13) := by ring
          _ ≤ 13 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({13} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({11, 19} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11, 19} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 13)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11, 19} : Finset ℕ) ⊆ (∏ r ∈ ({11, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 19} : Finset ℕ), r) = 209 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 13 ({3, 17, 23} : Finset ℕ)) (w20Kappa 11 ({13} : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 13 ({3, 17, 23} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 17, 23} : Finset ℕ))) ×ˢ ((insert 13 ({3, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 13 ({3, 17, 23} : Finset ℕ)) (w20Kappa 19 ({13} : Finset ℕ)) = ((28 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 13 ({3, 17, 23} : Finset ℕ)) 19 = ((11 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 17, 23} : Finset ℕ))) ×ˢ ((insert 13 ({3, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 17), (3, 13), (13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((672 : ℚ) / 391)) + (51 : ℚ) / (45747 : ℚ) ≤
        ∑ s ∈ ({11, 19} : Finset ℕ), (s : ℚ) * (((672 : ℚ) / 391) - (w20Fprod (insert 13 ({3, 17, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 17, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (C := ({13} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 13 ({3, 17, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 17, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 29
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((18720 : ℚ) / 11339) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({3, 17, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((18720 : ℚ) / 11339) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 102051 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({3, 17, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({3, 17, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({3, 17, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p) = 102051 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 10092 ≤ D := by
        have hED0 : w8Cofactor D 29 * 29 ^ D.factorization 29 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 29)
        have hres0 : 12 * 29 ≤ w8Cofactor D 29 :=
          hres 29 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 29 ^ 1 ≤ 29 ^ D.factorization 29 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 29 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 29) * 29 ^ 1 ≤ w8Cofactor D 29 * 29 ^ D.factorization 29 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 10092 = (12 * 29) * 29 ^ 1 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 29 * 29 ≤ D := by
        have hresq : 12 * 29 ≤ D' := by
          have h1 := hres 29 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 29 * 29 = 29 * (12 * 29) := by ring
          _ ≤ 29 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({29} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({11, 19} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11, 19} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11, 19} : Finset ℕ) ⊆ (∏ r ∈ ({11, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 19} : Finset ℕ), r) = 209 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({3, 17, 23} : Finset ℕ)) (w20Kappa 11 ({29} : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({3, 17, 23} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 17, 23} : Finset ℕ))) ×ˢ ((insert 29 ({3, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 29 ({3, 17, 23} : Finset ℕ)) (w20Kappa 19 ({29} : Finset ℕ)) = ((26 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 29 ({3, 17, 23} : Finset ℕ)) 19 = ((1 : ℚ) / 51) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 17, 23} : Finset ℕ))) ×ˢ ((insert 29 ({3, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((18720 : ℚ) / 11339)) + (51 : ℚ) / (102051 : ℚ) ≤
        ∑ s ∈ ({11, 19} : Finset ℕ), (s : ℚ) * (((18720 : ℚ) / 11339) - (w20Fprod (insert 29 ({3, 17, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 17, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (C := ({29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({3, 17, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 17, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_11_b1 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({3, 17} : Finset ℕ)) (hb3 : D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hqD' : ¬ q ∣ D' := fun h => hqM (dvd_trans h hD'dvdMc)
  have hvq1 : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
    intro s hs
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 17} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqPV : q ∉ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsB] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hcofDq : w8Cofactor D q = D' := by
    unfold w8Cofactor
    rw [hvq1, pow_one, hDeq]
    exact Nat.mul_div_cancel_left D' hq.pos
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    exfalso
    have h3ge : 4 ≤ D.factorization 3 := by
      rw [hexpD 3 (haqD 3 (by decide))]
      by_contra hvlt
      push_neg at hvlt
      have hDeqD' : D' = 3 ^ D'.factorization 3 * 17 ^ D'.factorization 17 := by
        have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
        rw [hSeq] at h
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
        exact h
      have hcof : w8Cofactor D 17 = 5 * 3 ^ D'.factorization 3 := by
        unfold w8Cofactor
        rw [hexpD 17 (haqD 17 (by decide))]
        nth_rewrite 1 [hDeq]
        nth_rewrite 1 [hDeqD']
        rw [show 5 * (3 ^ D'.factorization 3 * 17 ^ D'.factorization 17) =
            17 ^ D'.factorization 17 * (5 * 3 ^ D'.factorization 3) from by ring]
        exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 17 by norm_num))
      have hresb : 12 * 17 ≤ w8Cofactor D 17 :=
        hres 17 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1 5)
      rw [hcof] at hresb
      have hpow : 5 * 3 ^ D'.factorization 3 ≤ 5 * 3 ^ (4 - 1) :=
        Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by norm_num) (by omega))
      norm_num at hpow hresb
      omega
    omega
  · -- q = 7
    exfalso
    have h3ge : 4 ≤ D.factorization 3 := by
      rw [hexpD 3 (haqD 3 (by decide))]
      by_contra hvlt
      push_neg at hvlt
      have hDeqD' : D' = 3 ^ D'.factorization 3 * 17 ^ D'.factorization 17 := by
        have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
        rw [hSeq] at h
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
        exact h
      have hcof : w8Cofactor D 17 = 7 * 3 ^ D'.factorization 3 := by
        unfold w8Cofactor
        rw [hexpD 17 (haqD 17 (by decide))]
        nth_rewrite 1 [hDeq]
        nth_rewrite 1 [hDeqD']
        rw [show 7 * (3 ^ D'.factorization 3 * 17 ^ D'.factorization 17) =
            17 ^ D'.factorization 17 * (7 * 3 ^ D'.factorization 3) from by ring]
        exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 17 by norm_num))
      have hresb : 12 * 17 ≤ w8Cofactor D 17 :=
        hres 17 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1 7)
      rw [hcof] at hresb
      have hpow : 7 * 3 ^ D'.factorization 3 ≤ 7 * 3 ^ (4 - 1) :=
        Nat.mul_le_mul_left 7 (Nat.pow_le_pow_right (by norm_num) (by omega))
      norm_num at hpow hresb
      omega
    omega
  · -- q = 13
    exfalso
    have h3ge : 3 ≤ D.factorization 3 := by
      rw [hexpD 3 (haqD 3 (by decide))]
      by_contra hvlt
      push_neg at hvlt
      have hDeqD' : D' = 3 ^ D'.factorization 3 * 17 ^ D'.factorization 17 := by
        have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
        rw [hSeq] at h
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
        exact h
      have hcof : w8Cofactor D 17 = 13 * 3 ^ D'.factorization 3 := by
        unfold w8Cofactor
        rw [hexpD 17 (haqD 17 (by decide))]
        nth_rewrite 1 [hDeq]
        nth_rewrite 1 [hDeqD']
        rw [show 13 * (3 ^ D'.factorization 3 * 17 ^ D'.factorization 17) =
            17 ^ D'.factorization 17 * (13 * 3 ^ D'.factorization 3) from by ring]
        exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 17 by norm_num))
      have hresb : 12 * 17 ≤ w8Cofactor D 17 :=
        hres 17 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1 13)
      rw [hcof] at hresb
      have hpow : 13 * 3 ^ D'.factorization 3 ≤ 13 * 3 ^ (3 - 1) :=
        Nat.mul_le_mul_left 13 (Nat.pow_le_pow_right (by norm_num) (by omega))
      norm_num at hpow hresb
      omega
    omega
  · -- q = 29
    exfalso
    have h3ge : 2 ≤ D.factorization 3 := by
      rw [hexpD 3 (haqD 3 (by decide))]
      by_contra hvlt
      push_neg at hvlt
      have hDeqD' : D' = 3 ^ D'.factorization 3 * 17 ^ D'.factorization 17 := by
        have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
        rw [hSeq] at h
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
        exact h
      have hcof : w8Cofactor D 17 = 29 * 3 ^ D'.factorization 3 := by
        unfold w8Cofactor
        rw [hexpD 17 (haqD 17 (by decide))]
        nth_rewrite 1 [hDeq]
        nth_rewrite 1 [hDeqD']
        rw [show 29 * (3 ^ D'.factorization 3 * 17 ^ D'.factorization 17) =
            17 ^ D'.factorization 17 * (29 * 3 ^ D'.factorization 3) from by ring]
        exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 17 by norm_num))
      have hresb : 12 * 17 ≤ w8Cofactor D 17 :=
        hres 17 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1 29)
      rw [hcof] at hresb
      have hpow : 29 * 3 ^ D'.factorization 3 ≤ 29 * 3 ^ (2 - 1) :=
        Nat.mul_le_mul_left 29 (Nat.pow_le_pow_right (by norm_num) (by omega))
      norm_num at hpow hresb
      omega
    omega

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_11_b2 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({3, 17} : Finset ℕ)) (hb3 : ¬ D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hqD' : ¬ q ∣ D' := fun h => hqM (dvd_trans h hD'dvdMc)
  have hvq1 : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
    intro s hs
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 17} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqPV : q ∉ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsB] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hcofDq : w8Cofactor D q = D' := by
    unfold w8Cofactor
    rw [hvq1, pow_one, hDeq]
    exact Nat.mul_div_cancel_left D' hq.pos
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 4 else if p = 5 then 1 else if p = 17 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 5
        omega
      · show 4 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 3 ^ D'.factorization 3 * 17 ^ D'.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 17 = 5 * 3 ^ D'.factorization 3 := by
          unfold w8Cofactor
          rw [hexpD 17 (haqD 17 (by decide))]
          nth_rewrite 1 [hDeq]
          nth_rewrite 1 [hDeqD']
          rw [show 5 * (3 ^ D'.factorization 3 * 17 ^ D'.factorization 17) =
              17 ^ D'.factorization 17 * (5 * 3 ^ D'.factorization 3) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 17 by norm_num))
        have hbD' : 17 ∣ D' := (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
        have hresb : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right hbD' 5)
        rw [hcof] at hresb
        have hpow : 5 * 3 ^ D'.factorization 3 ≤ 5 * 3 ^ (4 - 1) :=
          Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at hpow hresb
        omega
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((484 : ℚ) / 255) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 4 else if p = 5 then 1 else if p = 17 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({3, 17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 4 else if p = 5 then 1 else if p = 17 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((484 : ℚ) / 255) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 6885 ≤ D := by
      have hprodle : (∏ p ∈ (insert 5 ({3, 17} : Finset ℕ)), p ^ (fun p => if p = 3 then 4 else if p = 5 then 1 else if p = 17 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 5 ({3, 17} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 5 ({3, 17} : Finset ℕ)), p ^ (fun p => if p = 3 then 4 else if p = 5 then 1 else if p = 17 then 1 else 1) p) = 6885 := by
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
      have h12q : 12 * 5 * 5 ≤ D := by
        have hresq : 12 * 5 ≤ D' := by
          have h1 := hres 5 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 5 * 5 = 5 * (12 * 5) := by ring
          _ ≤ 5 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({5} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({11, 19, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11, 19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11, 19, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11, 19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 5)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11, 19, 23} : Finset ℕ) ⊆ (∏ r ∈ ({11, 19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 19, 23} : Finset ℕ), r) = 4807 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 5 ({3, 17} : Finset ℕ)) (w20Kappa 11 ({5} : Finset ℕ)) = ((26 : ℚ) / 15) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 5 ({3, 17} : Finset ℕ)) 11 = ((1 : ℚ) / 15) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3, 17} : Finset ℕ))) ×ˢ ((insert 5 ({3, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = {(3, 5)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 5 ({3, 17} : Finset ℕ)) (w20Kappa 19 ({5} : Finset ℕ)) = ((156 : ℚ) / 85) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 5 ({3, 17} : Finset ℕ)) 19 = ((8 : ℚ) / 255) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3, 17} : Finset ℕ))) ×ˢ ((insert 5 ({3, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 17), (5, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 5 ({3, 17} : Finset ℕ)) (w20Kappa 23 ({5} : Finset ℕ)) = ((156 : ℚ) / 85) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 5 ({3, 17} : Finset ℕ)) 23 = ((8 : ℚ) / 255) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3, 17} : Finset ℕ))) ×ˢ ((insert 5 ({3, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 17), (5, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((484 : ℚ) / 255)) + (51 : ℚ) / (6885 : ℚ) ≤
        ∑ s ∈ ({11, 19, 23} : Finset ℕ), (s : ℚ) * (((484 : ℚ) / 255) - (w20Fprod (insert 5 ({3, 17} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({3, 17} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (C := ({5} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 5 ({3, 17} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({3, 17} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 4 else if p = 7 then 1 else if p = 17 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 7
        omega
      · show 4 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 3 ^ D'.factorization 3 * 17 ^ D'.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 17 = 7 * 3 ^ D'.factorization 3 := by
          unfold w8Cofactor
          rw [hexpD 17 (haqD 17 (by decide))]
          nth_rewrite 1 [hDeq]
          nth_rewrite 1 [hDeqD']
          rw [show 7 * (3 ^ D'.factorization 3 * 17 ^ D'.factorization 17) =
              17 ^ D'.factorization 17 * (7 * 3 ^ D'.factorization 3) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 17 by norm_num))
        have hbD' : 17 ∣ D' := (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
        have hresb : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right hbD' 7)
        rw [hcof] at hresb
        have hpow : 7 * 3 ^ D'.factorization 3 ≤ 7 * 3 ^ (4 - 1) :=
          Nat.mul_le_mul_left 7 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at hpow hresb
        omega
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((1936 : ℚ) / 1071) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 4 else if p = 7 then 1 else if p = 17 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 7 ({3, 17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 4 else if p = 7 then 1 else if p = 17 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((1936 : ℚ) / 1071) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 9639 ≤ D := by
      have hprodle : (∏ p ∈ (insert 7 ({3, 17} : Finset ℕ)), p ^ (fun p => if p = 3 then 4 else if p = 7 then 1 else if p = 17 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 7 ({3, 17} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 7 ({3, 17} : Finset ℕ)), p ^ (fun p => if p = 3 then 4 else if p = 7 then 1 else if p = 17 then 1 else 1) p) = 9639 := by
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
      have h12q : 12 * 7 * 7 ≤ D := by
        have hresq : 12 * 7 ≤ D' := by
          have h1 := hres 7 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 7 * 7 = 7 * (12 * 7) := by ring
          _ ≤ 7 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({7} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({11, 19, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11, 19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11, 19, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11, 19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 7)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11, 19, 23} : Finset ℕ) ⊆ (∏ r ∈ ({11, 19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 19, 23} : Finset ℕ), r) = 4807 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 7 ({3, 17} : Finset ℕ)) (w20Kappa 11 ({7} : Finset ℕ)) = ((104 : ℚ) / 63) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 7 ({3, 17} : Finset ℕ)) 11 = ((1 : ℚ) / 21) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 17} : Finset ℕ))) ×ˢ ((insert 7 ({3, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = {(3, 7)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 7 ({3, 17} : Finset ℕ)) (w20Kappa 19 ({7} : Finset ℕ)) = ((208 : ℚ) / 119) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 7 ({3, 17} : Finset ℕ)) 19 = ((9 : ℚ) / 119) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 17} : Finset ℕ))) ×ˢ ((insert 7 ({3, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 17), (3, 7), (7, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 7 ({3, 17} : Finset ℕ)) (w20Kappa 23 ({7} : Finset ℕ)) = ((208 : ℚ) / 119) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 7 ({3, 17} : Finset ℕ)) 23 = ((10 : ℚ) / 357) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 17} : Finset ℕ))) ×ˢ ((insert 7 ({3, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 17), (7, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((1936 : ℚ) / 1071)) + (51 : ℚ) / (9639 : ℚ) ≤
        ∑ s ∈ ({11, 19, 23} : Finset ℕ), (s : ℚ) * (((1936 : ℚ) / 1071) - (w20Fprod (insert 7 ({3, 17} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 17} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (C := ({7} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 7 ({3, 17} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 17} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 3 else if p = 13 then 1 else if p = 17 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 13
        omega
      · show 3 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 3 ^ D'.factorization 3 * 17 ^ D'.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 17 = 13 * 3 ^ D'.factorization 3 := by
          unfold w8Cofactor
          rw [hexpD 17 (haqD 17 (by decide))]
          nth_rewrite 1 [hDeq]
          nth_rewrite 1 [hDeqD']
          rw [show 13 * (3 ^ D'.factorization 3 * 17 ^ D'.factorization 17) =
              17 ^ D'.factorization 17 * (13 * 3 ^ D'.factorization 3) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 17 by norm_num))
        have hbD' : 17 ∣ D' := (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
        have hresb : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right hbD' 13)
        rw [hcof] at hresb
        have hpow : 13 * 3 ^ D'.factorization 3 ≤ 13 * 3 ^ (3 - 1) :=
          Nat.mul_le_mul_left 13 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at hpow hresb
        omega
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((1120 : ℚ) / 663) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 3 else if p = 13 then 1 else if p = 17 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 13 ({3, 17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 3 else if p = 13 then 1 else if p = 17 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((1120 : ℚ) / 663) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 5967 ≤ D := by
      have hprodle : (∏ p ∈ (insert 13 ({3, 17} : Finset ℕ)), p ^ (fun p => if p = 3 then 3 else if p = 13 then 1 else if p = 17 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 13 ({3, 17} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 13 ({3, 17} : Finset ℕ)), p ^ (fun p => if p = 3 then 3 else if p = 13 then 1 else if p = 17 then 1 else 1) p) = 5967 := by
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
      have h12q : 12 * 13 * 13 ≤ D := by
        have hresq : 12 * 13 ≤ D' := by
          have h1 := hres 13 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 13 * 13 = 13 * (12 * 13) := by ring
          _ ≤ 13 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({13} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({11, 19, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11, 19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11, 19, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11, 19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 13)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11, 19, 23} : Finset ℕ) ⊆ (∏ r ∈ ({11, 19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 19, 23} : Finset ℕ), r) = 4807 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 13 ({3, 17} : Finset ℕ)) (w20Kappa 11 ({13} : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 13 ({3, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 17} : Finset ℕ))) ×ˢ ((insert 13 ({3, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 13 ({3, 17} : Finset ℕ)) (w20Kappa 19 ({13} : Finset ℕ)) = ((28 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 13 ({3, 17} : Finset ℕ)) 19 = ((11 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 17} : Finset ℕ))) ×ˢ ((insert 13 ({3, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 17), (3, 13), (13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 13 ({3, 17} : Finset ℕ)) (w20Kappa 23 ({13} : Finset ℕ)) = ((28 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 13 ({3, 17} : Finset ℕ)) 23 = ((11 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 17} : Finset ℕ))) ×ˢ ((insert 13 ({3, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 17), (3, 13), (13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((1120 : ℚ) / 663)) + (51 : ℚ) / (5967 : ℚ) ≤
        ∑ s ∈ ({11, 19, 23} : Finset ℕ), (s : ℚ) * (((1120 : ℚ) / 663) - (w20Fprod (insert 13 ({3, 17} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 17} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (C := ({13} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 13 ({3, 17} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 17} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 29
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((780 : ℚ) / 493) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({3, 17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((780 : ℚ) / 493) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 10092 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({3, 17} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({3, 17} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({3, 17} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 17 then 1 else if p = 29 then 1 else 1) p) = 4437 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 10092 ≤ D := by
        have hED0 : w8Cofactor D 29 * 29 ^ D.factorization 29 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 29)
        have hres0 : 12 * 29 ≤ w8Cofactor D 29 :=
          hres 29 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 29 ^ 1 ≤ 29 ^ D.factorization 29 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 29 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 29) * 29 ^ 1 ≤ w8Cofactor D 29 * 29 ^ D.factorization 29 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 10092 = (12 * 29) * 29 ^ 1 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 29 * 29 ≤ D := by
        have hresq : 12 * 29 ≤ D' := by
          have h1 := hres 29 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 29 * 29 = 29 * (12 * 29) := by ring
          _ ≤ 29 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({29} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({11, 19, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11, 19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11, 19, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11, 19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11, 19, 23} : Finset ℕ) ⊆ (∏ r ∈ ({11, 19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 19, 23} : Finset ℕ), r) = 4807 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({3, 17} : Finset ℕ)) (w20Kappa 11 ({29} : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({3, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 17} : Finset ℕ))) ×ˢ ((insert 29 ({3, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 29 ({3, 17} : Finset ℕ)) (w20Kappa 19 ({29} : Finset ℕ)) = ((26 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 29 ({3, 17} : Finset ℕ)) 19 = ((1 : ℚ) / 51) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 17} : Finset ℕ))) ×ˢ ((insert 29 ({3, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 29 ({3, 17} : Finset ℕ)) (w20Kappa 23 ({29} : Finset ℕ)) = ((26 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 29 ({3, 17} : Finset ℕ)) 23 = ((1 : ℚ) / 51) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 17} : Finset ℕ))) ×ˢ ((insert 29 ({3, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((780 : ℚ) / 493)) + (51 : ℚ) / (10092 : ℚ) ≤
        ∑ s ∈ ({11, 19, 23} : Finset ℕ), (s : ℚ) * (((780 : ℚ) / 493) - (w20Fprod (insert 29 ({3, 17} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 17} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (C := ({29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({3, 17} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 17} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_12_b1 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({3, 19, 23} : Finset ℕ)) (hb3 : D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hqD' : ¬ q ∣ D' := fun h => hqM (dvd_trans h hD'dvdMc)
  have hvq1 : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
    intro s hs
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 19, 23} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqPV : q ∉ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsB] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hcofDq : w8Cofactor D q = D' := by
    unfold w8Cofactor
    rw [hvq1, pow_one, hDeq]
    exact Nat.mul_div_cancel_left D' hq.pos
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 5
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((768 : ℚ) / 437) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({3, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((768 : ℚ) / 437) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 6555 ≤ D := by
      have hprodle : (∏ p ∈ (insert 5 ({3, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 5 ({3, 19, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 5 ({3, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 5 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 6555 := by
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
      have h12q : 12 * 5 * 5 ≤ D := by
        have hresq : 12 * 5 ≤ D' := by
          have h1 := hres 5 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 5 * 5 = 5 * (12 * 5) := by ring
          _ ≤ 5 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({3, 5} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
      · omega
    have hmissD' : ∀ r ∈ ({11, 17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11, 17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 5)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11, 17, 187} : Finset ℕ) ⊆ (∏ r ∈ ({11, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 17} : Finset ℕ), r) = 187 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 5 ({3, 19, 23} : Finset ℕ)) (w20Kappa 11 ({3, 5} : Finset ℕ)) = ((8 : ℚ) / 5) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 5 ({3, 19, 23} : Finset ℕ)) 11 = ((1 : ℚ) / 15) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3, 19, 23} : Finset ℕ))) ×ˢ ((insert 5 ({3, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = {(3, 5)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 5 ({3, 19, 23} : Finset ℕ)) (w20Kappa 17 ({3, 5} : Finset ℕ)) = ((8 : ℚ) / 5) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 5 ({3, 19, 23} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3, 19, 23} : Finset ℕ))) ×ˢ ((insert 5 ({3, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 5 ({3, 19, 23} : Finset ℕ)) (w20Kappa 187 ({3, 5} : Finset ℕ)) = ((768 : ℚ) / 437) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 5 ({3, 19, 23} : Finset ℕ)) 187 = ((1 : ℚ) / 437) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3, 19, 23} : Finset ℕ))) ×ˢ ((insert 5 ({3, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = {(19, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((768 : ℚ) / 437)) + (51 : ℚ) / (6555 : ℚ) ≤
        ∑ s ∈ ({11, 17, 187} : Finset ℕ), (s : ℚ) * (((768 : ℚ) / 437) - (w20Fprod (insert 5 ({3, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)) - w20Cross2 (insert 5 ({3, 19, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (C := ({3, 5} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 5 ({3, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 5} : Finset ℕ)) - w20Cross2 (insert 5 ({3, 19, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 7
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((5120 : ℚ) / 3059) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 7 ({3, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((5120 : ℚ) / 3059) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 9177 ≤ D := by
      have hprodle : (∏ p ∈ (insert 7 ({3, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 7 ({3, 19, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 7 ({3, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 9177 := by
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
      have h12q : 12 * 7 * 7 ≤ D := by
        have hresq : 12 * 7 ≤ D' := by
          have h1 := hres 7 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 7 * 7 = 7 * (12 * 7) := by ring
          _ ≤ 7 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({3, 7} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
      · omega
    have hmissD' : ∀ r ∈ ({11, 17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11, 17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 7)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11, 17, 187} : Finset ℕ) ⊆ (∏ r ∈ ({11, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 17} : Finset ℕ), r) = 187 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 7 ({3, 19, 23} : Finset ℕ)) (w20Kappa 11 ({3, 7} : Finset ℕ)) = ((32 : ℚ) / 21) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 7 ({3, 19, 23} : Finset ℕ)) 11 = ((1 : ℚ) / 21) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 19, 23} : Finset ℕ))) ×ˢ ((insert 7 ({3, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = {(3, 7)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 7 ({3, 19, 23} : Finset ℕ)) (w20Kappa 17 ({3, 7} : Finset ℕ)) = ((32 : ℚ) / 21) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 7 ({3, 19, 23} : Finset ℕ)) 17 = ((1 : ℚ) / 21) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 19, 23} : Finset ℕ))) ×ˢ ((insert 7 ({3, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 7 ({3, 19, 23} : Finset ℕ)) (w20Kappa 187 ({3, 7} : Finset ℕ)) = ((5120 : ℚ) / 3059) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 7 ({3, 19, 23} : Finset ℕ)) 187 = ((1 : ℚ) / 437) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 19, 23} : Finset ℕ))) ×ˢ ((insert 7 ({3, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = {(19, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((5120 : ℚ) / 3059)) + (51 : ℚ) / (9177 : ℚ) ≤
        ∑ s ∈ ({11, 17, 187} : Finset ℕ), (s : ℚ) * (((5120 : ℚ) / 3059) - (w20Fprod (insert 7 ({3, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 19, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (C := ({3, 7} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 7 ({3, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 19, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 13 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 13
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((8960 : ℚ) / 5681) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 13 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 13 ({3, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 13 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((8960 : ℚ) / 5681) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 17043 ≤ D := by
      have hprodle : (∏ p ∈ (insert 13 ({3, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 13 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 13 ({3, 19, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 13 ({3, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 13 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 17043 := by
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
      have h12q : 12 * 13 * 13 ≤ D := by
        have hresq : 12 * 13 ≤ D' := by
          have h1 := hres 13 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 13 * 13 = 13 * (12 * 13) := by ring
          _ ≤ 13 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({3, 13} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
      · omega
    have hmissD' : ∀ r ∈ ({11, 17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11, 17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 13)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11, 17, 187} : Finset ℕ) ⊆ (∏ r ∈ ({11, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 17} : Finset ℕ), r) = 187 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 13 ({3, 19, 23} : Finset ℕ)) (w20Kappa 11 ({3, 13} : Finset ℕ)) = ((4 : ℚ) / 3) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 13 ({3, 19, 23} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 19, 23} : Finset ℕ))) ×ˢ ((insert 13 ({3, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 13 ({3, 19, 23} : Finset ℕ)) (w20Kappa 17 ({3, 13} : Finset ℕ)) = ((56 : ℚ) / 39) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 13 ({3, 19, 23} : Finset ℕ)) 17 = ((1 : ℚ) / 39) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 19, 23} : Finset ℕ))) ×ˢ ((insert 13 ({3, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 13)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 13 ({3, 19, 23} : Finset ℕ)) (w20Kappa 187 ({3, 13} : Finset ℕ)) = ((8960 : ℚ) / 5681) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 13 ({3, 19, 23} : Finset ℕ)) 187 = ((55 : ℚ) / 5681) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 19, 23} : Finset ℕ))) ×ˢ ((insert 13 ({3, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = {(19, 23), (13, 19), (13, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((8960 : ℚ) / 5681)) + (51 : ℚ) / (17043 : ℚ) ≤
        ∑ s ∈ ({11, 17, 187} : Finset ℕ), (s : ℚ) * (((8960 : ℚ) / 5681) - (w20Fprod (insert 13 ({3, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 19, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (C := ({3, 13} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 13 ({3, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 19, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 29
        omega
      · show 1 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((19200 : ℚ) / 12673) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({3, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((19200 : ℚ) / 12673) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 38019 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({3, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({3, 19, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({3, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p) = 38019 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 10092 ≤ D := by
        have hED0 : w8Cofactor D 29 * 29 ^ D.factorization 29 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 29)
        have hres0 : 12 * 29 ≤ w8Cofactor D 29 :=
          hres 29 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 29 ^ 1 ≤ 29 ^ D.factorization 29 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 29 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 29) * 29 ^ 1 ≤ w8Cofactor D 29 * 29 ^ D.factorization 29 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 10092 = (12 * 29) * 29 ^ 1 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 29 * 29 ≤ D := by
        have hresq : 12 * 29 ≤ D' := by
          have h1 := hres 29 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 29 * 29 = 29 * (12 * 29) := by ring
          _ ≤ 29 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({3, 29} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · exact hb3
      · omega
    have hmissD' : ∀ r ∈ ({11, 17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11, 17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11, 17, 187} : Finset ℕ) ⊆ (∏ r ∈ ({11, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 17} : Finset ℕ), r) = 187 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({3, 19, 23} : Finset ℕ)) (w20Kappa 11 ({3, 29} : Finset ℕ)) = ((4 : ℚ) / 3) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({3, 19, 23} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 19, 23} : Finset ℕ))) ×ˢ ((insert 29 ({3, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 29 ({3, 19, 23} : Finset ℕ)) (w20Kappa 17 ({3, 29} : Finset ℕ)) = ((4 : ℚ) / 3) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 29 ({3, 19, 23} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 19, 23} : Finset ℕ))) ×ˢ ((insert 29 ({3, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 29 ({3, 19, 23} : Finset ℕ)) (w20Kappa 187 ({3, 29} : Finset ℕ)) = ((19200 : ℚ) / 12673) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 29 ({3, 19, 23} : Finset ℕ)) 187 = ((71 : ℚ) / 12673) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 19, 23} : Finset ℕ))) ×ˢ ((insert 29 ({3, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = {(19, 23), (19, 29), (23, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((19200 : ℚ) / 12673)) + (51 : ℚ) / (38019 : ℚ) ≤
        ∑ s ∈ ({11, 17, 187} : Finset ℕ), (s : ℚ) * (((19200 : ℚ) / 12673) - (w20Fprod (insert 29 ({3, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 19, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (C := ({3, 29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({3, 19, 23} : Finset ℕ)) (w20Kappa s ({3, 29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 19, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_12_b2 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({3, 19, 23} : Finset ℕ)) (hb3 : ¬ D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hqD' : ¬ q ∣ D' := fun h => hqM (dvd_trans h hD'dvdMc)
  have hvq1 : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
    intro s hs
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 19, 23} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqPV : q ∉ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsB] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hcofDq : w8Cofactor D q = D' := by
    unfold w8Cofactor
    rw [hvq1, pow_one, hDeq]
    exact Nat.mul_div_cancel_left D' hq.pos
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 5 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 5
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((832 : ℚ) / 437) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 5 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({3, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 5 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((832 : ℚ) / 437) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 19665 ≤ D := by
      have hprodle : (∏ p ∈ (insert 5 ({3, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 5 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 5 ({3, 19, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 5 ({3, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 5 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 19665 := by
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
      have h12q : 12 * 5 * 5 ≤ D := by
        have hresq : 12 * 5 ≤ D' := by
          have h1 := hres 5 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 5 * 5 = 5 * (12 * 5) := by ring
          _ ≤ 5 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({5} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({11, 17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11, 17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 5)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11, 17} : Finset ℕ) ⊆ (∏ r ∈ ({11, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 17} : Finset ℕ), r) = 187 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 5 ({3, 19, 23} : Finset ℕ)) (w20Kappa 11 ({5} : Finset ℕ)) = ((26 : ℚ) / 15) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 5 ({3, 19, 23} : Finset ℕ)) 11 = ((1 : ℚ) / 15) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3, 19, 23} : Finset ℕ))) ×ˢ ((insert 5 ({3, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = {(3, 5)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 5 ({3, 19, 23} : Finset ℕ)) (w20Kappa 17 ({5} : Finset ℕ)) = ((26 : ℚ) / 15) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 5 ({3, 19, 23} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3, 19, 23} : Finset ℕ))) ×ˢ ((insert 5 ({3, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((832 : ℚ) / 437)) + (51 : ℚ) / (19665 : ℚ) ≤
        ∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((832 : ℚ) / 437) - (w20Fprod (insert 5 ({3, 19, 23} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({3, 19, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (C := ({5} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 5 ({3, 19, 23} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({3, 19, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 7
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((16640 : ℚ) / 9177) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 7 ({3, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((16640 : ℚ) / 9177) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 27531 ≤ D := by
      have hprodle : (∏ p ∈ (insert 7 ({3, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 7 ({3, 19, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 7 ({3, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 27531 := by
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
      have h12q : 12 * 7 * 7 ≤ D := by
        have hresq : 12 * 7 ≤ D' := by
          have h1 := hres 7 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 7 * 7 = 7 * (12 * 7) := by ring
          _ ≤ 7 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({7} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({11, 17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11, 17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 7)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11, 17} : Finset ℕ) ⊆ (∏ r ∈ ({11, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 17} : Finset ℕ), r) = 187 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 7 ({3, 19, 23} : Finset ℕ)) (w20Kappa 11 ({7} : Finset ℕ)) = ((104 : ℚ) / 63) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 7 ({3, 19, 23} : Finset ℕ)) 11 = ((1 : ℚ) / 21) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 19, 23} : Finset ℕ))) ×ˢ ((insert 7 ({3, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = {(3, 7)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 7 ({3, 19, 23} : Finset ℕ)) (w20Kappa 17 ({7} : Finset ℕ)) = ((104 : ℚ) / 63) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 7 ({3, 19, 23} : Finset ℕ)) 17 = ((1 : ℚ) / 21) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 19, 23} : Finset ℕ))) ×ˢ ((insert 7 ({3, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((16640 : ℚ) / 9177)) + (51 : ℚ) / (27531 : ℚ) ≤
        ∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((16640 : ℚ) / 9177) - (w20Fprod (insert 7 ({3, 19, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 19, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (C := ({7} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 7 ({3, 19, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 19, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 13 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 13
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((2240 : ℚ) / 1311) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 13 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 13 ({3, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 13 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((2240 : ℚ) / 1311) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 51129 ≤ D := by
      have hprodle : (∏ p ∈ (insert 13 ({3, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 13 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 13 ({3, 19, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 13 ({3, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 13 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 51129 := by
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
      have h12q : 12 * 13 * 13 ≤ D := by
        have hresq : 12 * 13 ≤ D' := by
          have h1 := hres 13 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 13 * 13 = 13 * (12 * 13) := by ring
          _ ≤ 13 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({13} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({11, 17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11, 17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 13)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11, 17} : Finset ℕ) ⊆ (∏ r ∈ ({11, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 17} : Finset ℕ), r) = 187 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 13 ({3, 19, 23} : Finset ℕ)) (w20Kappa 11 ({13} : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 13 ({3, 19, 23} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 19, 23} : Finset ℕ))) ×ˢ ((insert 13 ({3, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 13 ({3, 19, 23} : Finset ℕ)) (w20Kappa 17 ({13} : Finset ℕ)) = ((14 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 13 ({3, 19, 23} : Finset ℕ)) 17 = ((1 : ℚ) / 39) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 19, 23} : Finset ℕ))) ×ˢ ((insert 13 ({3, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 13)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((2240 : ℚ) / 1311)) + (51 : ℚ) / (51129 : ℚ) ≤
        ∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((2240 : ℚ) / 1311) - (w20Fprod (insert 13 ({3, 19, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 19, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (C := ({13} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 13 ({3, 19, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 19, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 29
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((20800 : ℚ) / 12673) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({3, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((20800 : ℚ) / 12673) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 114057 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({3, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({3, 19, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({3, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p) = 114057 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 10092 ≤ D := by
        have hED0 : w8Cofactor D 29 * 29 ^ D.factorization 29 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 29)
        have hres0 : 12 * 29 ≤ w8Cofactor D 29 :=
          hres 29 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 29 ^ 1 ≤ 29 ^ D.factorization 29 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 29 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 29) * 29 ^ 1 ≤ w8Cofactor D 29 * 29 ^ D.factorization 29 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 10092 = (12 * 29) * 29 ^ 1 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 29 * 29 ≤ D := by
        have hresq : 12 * 29 ≤ D' := by
          have h1 := hres 29 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 29 * 29 = 29 * (12 * 29) := by ring
          _ ≤ 29 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({29} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({11, 17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11, 17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11, 17} : Finset ℕ) ⊆ (∏ r ∈ ({11, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 17} : Finset ℕ), r) = 187 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({3, 19, 23} : Finset ℕ)) (w20Kappa 11 ({29} : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({3, 19, 23} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 19, 23} : Finset ℕ))) ×ˢ ((insert 29 ({3, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 29 ({3, 19, 23} : Finset ℕ)) (w20Kappa 17 ({29} : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 29 ({3, 19, 23} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 19, 23} : Finset ℕ))) ×ˢ ((insert 29 ({3, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((20800 : ℚ) / 12673)) + (51 : ℚ) / (114057 : ℚ) ≤
        ∑ s ∈ ({11, 17} : Finset ℕ), (s : ℚ) * (((20800 : ℚ) / 12673) - (w20Fprod (insert 29 ({3, 19, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 19, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (C := ({29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({3, 19, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 19, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_13_b1 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({3, 19} : Finset ℕ)) (hb3 : D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hqD' : ¬ q ∣ D' := fun h => hqM (dvd_trans h hD'dvdMc)
  have hvq1 : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
    intro s hs
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 19} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqPV : q ∉ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsB] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hcofDq : w8Cofactor D q = D' := by
    unfold w8Cofactor
    rw [hvq1, pow_one, hDeq]
    exact Nat.mul_div_cancel_left D' hq.pos
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    exfalso
    have h3ge : 4 ≤ D.factorization 3 := by
      rw [hexpD 3 (haqD 3 (by decide))]
      by_contra hvlt
      push_neg at hvlt
      have hDeqD' : D' = 3 ^ D'.factorization 3 * 19 ^ D'.factorization 19 := by
        have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
        rw [hSeq] at h
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
        exact h
      have hcof : w8Cofactor D 19 = 5 * 3 ^ D'.factorization 3 := by
        unfold w8Cofactor
        rw [hexpD 19 (haqD 19 (by decide))]
        nth_rewrite 1 [hDeq]
        nth_rewrite 1 [hDeqD']
        rw [show 5 * (3 ^ D'.factorization 3 * 19 ^ D'.factorization 19) =
            19 ^ D'.factorization 19 * (5 * 3 ^ D'.factorization 3) from by ring]
        exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 19 by norm_num))
      have hresb : 12 * 19 ≤ w8Cofactor D 19 :=
        hres 19 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1 5)
      rw [hcof] at hresb
      have hpow : 5 * 3 ^ D'.factorization 3 ≤ 5 * 3 ^ (4 - 1) :=
        Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by norm_num) (by omega))
      norm_num at hpow hresb
      omega
    omega
  · -- q = 7
    exfalso
    have h3ge : 4 ≤ D.factorization 3 := by
      rw [hexpD 3 (haqD 3 (by decide))]
      by_contra hvlt
      push_neg at hvlt
      have hDeqD' : D' = 3 ^ D'.factorization 3 * 19 ^ D'.factorization 19 := by
        have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
        rw [hSeq] at h
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
        exact h
      have hcof : w8Cofactor D 19 = 7 * 3 ^ D'.factorization 3 := by
        unfold w8Cofactor
        rw [hexpD 19 (haqD 19 (by decide))]
        nth_rewrite 1 [hDeq]
        nth_rewrite 1 [hDeqD']
        rw [show 7 * (3 ^ D'.factorization 3 * 19 ^ D'.factorization 19) =
            19 ^ D'.factorization 19 * (7 * 3 ^ D'.factorization 3) from by ring]
        exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 19 by norm_num))
      have hresb : 12 * 19 ≤ w8Cofactor D 19 :=
        hres 19 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1 7)
      rw [hcof] at hresb
      have hpow : 7 * 3 ^ D'.factorization 3 ≤ 7 * 3 ^ (4 - 1) :=
        Nat.mul_le_mul_left 7 (Nat.pow_le_pow_right (by norm_num) (by omega))
      norm_num at hpow hresb
      omega
    omega
  · -- q = 13
    exfalso
    have h3ge : 3 ≤ D.factorization 3 := by
      rw [hexpD 3 (haqD 3 (by decide))]
      by_contra hvlt
      push_neg at hvlt
      have hDeqD' : D' = 3 ^ D'.factorization 3 * 19 ^ D'.factorization 19 := by
        have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
        rw [hSeq] at h
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
        exact h
      have hcof : w8Cofactor D 19 = 13 * 3 ^ D'.factorization 3 := by
        unfold w8Cofactor
        rw [hexpD 19 (haqD 19 (by decide))]
        nth_rewrite 1 [hDeq]
        nth_rewrite 1 [hDeqD']
        rw [show 13 * (3 ^ D'.factorization 3 * 19 ^ D'.factorization 19) =
            19 ^ D'.factorization 19 * (13 * 3 ^ D'.factorization 3) from by ring]
        exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 19 by norm_num))
      have hresb : 12 * 19 ≤ w8Cofactor D 19 :=
        hres 19 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1 13)
      rw [hcof] at hresb
      have hpow : 13 * 3 ^ D'.factorization 3 ≤ 13 * 3 ^ (3 - 1) :=
        Nat.mul_le_mul_left 13 (Nat.pow_le_pow_right (by norm_num) (by omega))
      norm_num at hpow hresb
      omega
    omega
  · -- q = 29
    exfalso
    have h3ge : 2 ≤ D.factorization 3 := by
      rw [hexpD 3 (haqD 3 (by decide))]
      by_contra hvlt
      push_neg at hvlt
      have hDeqD' : D' = 3 ^ D'.factorization 3 * 19 ^ D'.factorization 19 := by
        have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
        rw [hSeq] at h
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
        exact h
      have hcof : w8Cofactor D 19 = 29 * 3 ^ D'.factorization 3 := by
        unfold w8Cofactor
        rw [hexpD 19 (haqD 19 (by decide))]
        nth_rewrite 1 [hDeq]
        nth_rewrite 1 [hDeqD']
        rw [show 29 * (3 ^ D'.factorization 3 * 19 ^ D'.factorization 19) =
            19 ^ D'.factorization 19 * (29 * 3 ^ D'.factorization 3) from by ring]
        exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 19 by norm_num))
      have hresb : 12 * 19 ≤ w8Cofactor D 19 :=
        hres 19 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1 29)
      rw [hcof] at hresb
      have hpow : 29 * 3 ^ D'.factorization 3 ≤ 29 * 3 ^ (2 - 1) :=
        Nat.mul_le_mul_left 29 (Nat.pow_le_pow_right (by norm_num) (by omega))
      norm_num at hpow hresb
      omega
    omega

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_13_b2 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({3, 19} : Finset ℕ)) (hb3 : ¬ D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hqD' : ¬ q ∣ D' := fun h => hqM (dvd_trans h hD'dvdMc)
  have hvq1 : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
    intro s hs
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 19} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqPV : q ∉ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsB] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hcofDq : w8Cofactor D q = D' := by
    unfold w8Cofactor
    rw [hvq1, pow_one, hDeq]
    exact Nat.mul_div_cancel_left D' hq.pos
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 4 else if p = 5 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 5
        omega
      · show 4 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 3 ^ D'.factorization 3 * 19 ^ D'.factorization 19 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 19 = 5 * 3 ^ D'.factorization 3 := by
          unfold w8Cofactor
          rw [hexpD 19 (haqD 19 (by decide))]
          nth_rewrite 1 [hDeq]
          nth_rewrite 1 [hDeqD']
          rw [show 5 * (3 ^ D'.factorization 3 * 19 ^ D'.factorization 19) =
              19 ^ D'.factorization 19 * (5 * 3 ^ D'.factorization 3) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 19 by norm_num))
        have hbD' : 19 ∣ D' := (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
        have hresb : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right hbD' 5)
        rw [hcof] at hresb
        have hpow : 5 * 3 ^ D'.factorization 3 ≤ 5 * 3 ^ (4 - 1) :=
          Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at hpow hresb
        omega
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((968 : ℚ) / 513) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 4 else if p = 5 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({3, 19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 4 else if p = 5 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((968 : ℚ) / 513) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 7695 ≤ D := by
      have hprodle : (∏ p ∈ (insert 5 ({3, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 4 else if p = 5 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 5 ({3, 19} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 5 ({3, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 4 else if p = 5 then 1 else if p = 19 then 1 else 1) p) = 7695 := by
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
      have h12q : 12 * 5 * 5 ≤ D := by
        have hresq : 12 * 5 ≤ D' := by
          have h1 := hres 5 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 5 * 5 = 5 * (12 * 5) := by ring
          _ ≤ 5 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({5} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({11, 17, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11, 17, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11, 17, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11, 17, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 17, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 17, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 5)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11, 17, 23} : Finset ℕ) ⊆ (∏ r ∈ ({11, 17, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 17, 23} : Finset ℕ), r) = 4301 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 5 ({3, 19} : Finset ℕ)) (w20Kappa 11 ({5} : Finset ℕ)) = ((26 : ℚ) / 15) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 5 ({3, 19} : Finset ℕ)) 11 = ((1 : ℚ) / 15) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3, 19} : Finset ℕ))) ×ˢ ((insert 5 ({3, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = {(3, 5)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 5 ({3, 19} : Finset ℕ)) (w20Kappa 17 ({5} : Finset ℕ)) = ((26 : ℚ) / 15) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 5 ({3, 19} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3, 19} : Finset ℕ))) ×ˢ ((insert 5 ({3, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 5 ({3, 19} : Finset ℕ)) (w20Kappa 23 ({5} : Finset ℕ)) = ((104 : ℚ) / 57) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 5 ({3, 19} : Finset ℕ)) 23 = ((8 : ℚ) / 285) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3, 19} : Finset ℕ))) ×ˢ ((insert 5 ({3, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 19), (5, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((968 : ℚ) / 513)) + (51 : ℚ) / (7695 : ℚ) ≤
        ∑ s ∈ ({11, 17, 23} : Finset ℕ), (s : ℚ) * (((968 : ℚ) / 513) - (w20Fprod (insert 5 ({3, 19} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({3, 19} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (C := ({5} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 5 ({3, 19} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({3, 19} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 4 else if p = 7 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 7
        omega
      · show 4 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 3 ^ D'.factorization 3 * 19 ^ D'.factorization 19 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 19 = 7 * 3 ^ D'.factorization 3 := by
          unfold w8Cofactor
          rw [hexpD 19 (haqD 19 (by decide))]
          nth_rewrite 1 [hDeq]
          nth_rewrite 1 [hDeqD']
          rw [show 7 * (3 ^ D'.factorization 3 * 19 ^ D'.factorization 19) =
              19 ^ D'.factorization 19 * (7 * 3 ^ D'.factorization 3) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 19 by norm_num))
        have hbD' : 19 ∣ D' := (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
        have hresb : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right hbD' 7)
        rw [hcof] at hresb
        have hpow : 7 * 3 ^ D'.factorization 3 ≤ 7 * 3 ^ (4 - 1) :=
          Nat.mul_le_mul_left 7 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at hpow hresb
        omega
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((19360 : ℚ) / 10773) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 4 else if p = 7 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 7 ({3, 19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 4 else if p = 7 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((19360 : ℚ) / 10773) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 10773 ≤ D := by
      have hprodle : (∏ p ∈ (insert 7 ({3, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 4 else if p = 7 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 7 ({3, 19} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 7 ({3, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 4 else if p = 7 then 1 else if p = 19 then 1 else 1) p) = 10773 := by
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
      have h12q : 12 * 7 * 7 ≤ D := by
        have hresq : 12 * 7 ≤ D' := by
          have h1 := hres 7 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 7 * 7 = 7 * (12 * 7) := by ring
          _ ≤ 7 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({7} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({11, 17, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11, 17, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11, 17, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11, 17, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 17, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 17, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 7)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11, 17, 23} : Finset ℕ) ⊆ (∏ r ∈ ({11, 17, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 17, 23} : Finset ℕ), r) = 4301 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 7 ({3, 19} : Finset ℕ)) (w20Kappa 11 ({7} : Finset ℕ)) = ((104 : ℚ) / 63) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 7 ({3, 19} : Finset ℕ)) 11 = ((1 : ℚ) / 21) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 19} : Finset ℕ))) ×ˢ ((insert 7 ({3, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = {(3, 7)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 7 ({3, 19} : Finset ℕ)) (w20Kappa 17 ({7} : Finset ℕ)) = ((104 : ℚ) / 63) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 7 ({3, 19} : Finset ℕ)) 17 = ((1 : ℚ) / 21) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 19} : Finset ℕ))) ×ˢ ((insert 7 ({3, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 7 ({3, 19} : Finset ℕ)) (w20Kappa 23 ({7} : Finset ℕ)) = ((2080 : ℚ) / 1197) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 7 ({3, 19} : Finset ℕ)) 23 = ((10 : ℚ) / 399) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 19} : Finset ℕ))) ×ˢ ((insert 7 ({3, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 19), (7, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((19360 : ℚ) / 10773)) + (51 : ℚ) / (10773 : ℚ) ≤
        ∑ s ∈ ({11, 17, 23} : Finset ℕ), (s : ℚ) * (((19360 : ℚ) / 10773) - (w20Fprod (insert 7 ({3, 19} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 19} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (C := ({7} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 7 ({3, 19} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 19} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 3 else if p = 13 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 13
        omega
      · show 3 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 3 ^ D'.factorization 3 * 19 ^ D'.factorization 19 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 19 = 13 * 3 ^ D'.factorization 3 := by
          unfold w8Cofactor
          rw [hexpD 19 (haqD 19 (by decide))]
          nth_rewrite 1 [hDeq]
          nth_rewrite 1 [hDeqD']
          rw [show 13 * (3 ^ D'.factorization 3 * 19 ^ D'.factorization 19) =
              19 ^ D'.factorization 19 * (13 * 3 ^ D'.factorization 3) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 19 by norm_num))
        have hbD' : 19 ∣ D' := (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
        have hresb : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right hbD' 13)
        rw [hcof] at hresb
        have hpow : 13 * 3 ^ D'.factorization 3 ≤ 13 * 3 ^ (3 - 1) :=
          Nat.mul_le_mul_left 13 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at hpow hresb
        omega
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((11200 : ℚ) / 6669) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 3 else if p = 13 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 13 ({3, 19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 3 else if p = 13 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((11200 : ℚ) / 6669) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 6669 ≤ D := by
      have hprodle : (∏ p ∈ (insert 13 ({3, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 3 else if p = 13 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 13 ({3, 19} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 13 ({3, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 3 else if p = 13 then 1 else if p = 19 then 1 else 1) p) = 6669 := by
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
      have h12q : 12 * 13 * 13 ≤ D := by
        have hresq : 12 * 13 ≤ D' := by
          have h1 := hres 13 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 13 * 13 = 13 * (12 * 13) := by ring
          _ ≤ 13 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({13} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({11, 17, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11, 17, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11, 17, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11, 17, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 17, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 17, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 13)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11, 17, 23} : Finset ℕ) ⊆ (∏ r ∈ ({11, 17, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 17, 23} : Finset ℕ), r) = 4301 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 13 ({3, 19} : Finset ℕ)) (w20Kappa 11 ({13} : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 13 ({3, 19} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 19} : Finset ℕ))) ×ˢ ((insert 13 ({3, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 13 ({3, 19} : Finset ℕ)) (w20Kappa 17 ({13} : Finset ℕ)) = ((14 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 13 ({3, 19} : Finset ℕ)) 17 = ((1 : ℚ) / 39) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 19} : Finset ℕ))) ×ˢ ((insert 13 ({3, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 13)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 13 ({3, 19} : Finset ℕ)) (w20Kappa 23 ({13} : Finset ℕ)) = ((280 : ℚ) / 171) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 13 ({3, 19} : Finset ℕ)) 23 = ((35 : ℚ) / 741) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 19} : Finset ℕ))) ×ˢ ((insert 13 ({3, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 19), (3, 13), (13, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((11200 : ℚ) / 6669)) + (51 : ℚ) / (6669 : ℚ) ≤
        ∑ s ∈ ({11, 17, 23} : Finset ℕ), (s : ℚ) * (((11200 : ℚ) / 6669) - (w20Fprod (insert 13 ({3, 19} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 19} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (C := ({13} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 13 ({3, 19} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 19} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 2 else if p = 19 then 1 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 29
        omega
      · show 2 ≤ D.factorization 3
        omega
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((2600 : ℚ) / 1653) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 2 else if p = 19 then 1 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({3, 19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 2 else if p = 19 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((2600 : ℚ) / 1653) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 10092 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({3, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 19 then 1 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({3, 19} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({3, 19} : Finset ℕ)), p ^ (fun p => if p = 3 then 2 else if p = 19 then 1 else if p = 29 then 1 else 1) p) = 4959 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 10092 ≤ D := by
        have hED0 : w8Cofactor D 29 * 29 ^ D.factorization 29 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 29)
        have hres0 : 12 * 29 ≤ w8Cofactor D 29 :=
          hres 29 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 29 ^ 1 ≤ 29 ^ D.factorization 29 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 29 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 29) * 29 ^ 1 ≤ w8Cofactor D 29 * 29 ^ D.factorization 29 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 10092 = (12 * 29) * 29 ^ 1 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 29 * 29 ≤ D := by
        have hresq : 12 * 29 ≤ D' := by
          have h1 := hres 29 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 29 * 29 = 29 * (12 * 29) := by ring
          _ ≤ 29 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({29} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({11, 17, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11, 17, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11, 17, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11, 17, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 17, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 17, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11, 17, 23} : Finset ℕ) ⊆ (∏ r ∈ ({11, 17, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 17, 23} : Finset ℕ), r) = 4301 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({3, 19} : Finset ℕ)) (w20Kappa 11 ({29} : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({3, 19} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 19} : Finset ℕ))) ×ˢ ((insert 29 ({3, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 29 ({3, 19} : Finset ℕ)) (w20Kappa 17 ({29} : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 29 ({3, 19} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 19} : Finset ℕ))) ×ˢ ((insert 29 ({3, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 29 ({3, 19} : Finset ℕ)) (w20Kappa 23 ({29} : Finset ℕ)) = ((260 : ℚ) / 171) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 29 ({3, 19} : Finset ℕ)) 23 = ((1 : ℚ) / 57) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 19} : Finset ℕ))) ×ˢ ((insert 29 ({3, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((2600 : ℚ) / 1653)) + (51 : ℚ) / (10092 : ℚ) ≤
        ∑ s ∈ ({11, 17, 23} : Finset ℕ), (s : ℚ) * (((2600 : ℚ) / 1653) - (w20Fprod (insert 29 ({3, 19} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 19} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (C := ({29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({3, 19} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 19} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_14_b1 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({3, 23} : Finset ℕ)) (hb3 : D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hqD' : ¬ q ∣ D' := fun h => hqM (dvd_trans h hD'dvdMc)
  have hvq1 : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
    intro s hs
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 23} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqPV : q ∉ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsB] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hcofDq : w8Cofactor D q = D' := by
    unfold w8Cofactor
    rw [hvq1, pow_one, hDeq]
    exact Nat.mul_div_cancel_left D' hq.pos
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    exfalso
    have h3ge : 4 ≤ D.factorization 3 := by
      rw [hexpD 3 (haqD 3 (by decide))]
      by_contra hvlt
      push_neg at hvlt
      have hDeqD' : D' = 3 ^ D'.factorization 3 * 23 ^ D'.factorization 23 := by
        have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
        rw [hSeq] at h
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
        exact h
      have hcof : w8Cofactor D 23 = 5 * 3 ^ D'.factorization 3 := by
        unfold w8Cofactor
        rw [hexpD 23 (haqD 23 (by decide))]
        nth_rewrite 1 [hDeq]
        nth_rewrite 1 [hDeqD']
        rw [show 5 * (3 ^ D'.factorization 3 * 23 ^ D'.factorization 23) =
            23 ^ D'.factorization 23 * (5 * 3 ^ D'.factorization 3) from by ring]
        exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 23 by norm_num))
      have hresb : 12 * 23 ≤ w8Cofactor D 23 :=
        hres 23 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1 5)
      rw [hcof] at hresb
      have hpow : 5 * 3 ^ D'.factorization 3 ≤ 5 * 3 ^ (4 - 1) :=
        Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by norm_num) (by omega))
      norm_num at hpow hresb
      omega
    omega
  · -- q = 7
    exfalso
    have h3ge : 4 ≤ D.factorization 3 := by
      rw [hexpD 3 (haqD 3 (by decide))]
      by_contra hvlt
      push_neg at hvlt
      have hDeqD' : D' = 3 ^ D'.factorization 3 * 23 ^ D'.factorization 23 := by
        have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
        rw [hSeq] at h
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
        exact h
      have hcof : w8Cofactor D 23 = 7 * 3 ^ D'.factorization 3 := by
        unfold w8Cofactor
        rw [hexpD 23 (haqD 23 (by decide))]
        nth_rewrite 1 [hDeq]
        nth_rewrite 1 [hDeqD']
        rw [show 7 * (3 ^ D'.factorization 3 * 23 ^ D'.factorization 23) =
            23 ^ D'.factorization 23 * (7 * 3 ^ D'.factorization 3) from by ring]
        exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 23 by norm_num))
      have hresb : 12 * 23 ≤ w8Cofactor D 23 :=
        hres 23 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1 7)
      rw [hcof] at hresb
      have hpow : 7 * 3 ^ D'.factorization 3 ≤ 7 * 3 ^ (4 - 1) :=
        Nat.mul_le_mul_left 7 (Nat.pow_le_pow_right (by norm_num) (by omega))
      norm_num at hpow hresb
      omega
    omega
  · -- q = 13
    exfalso
    have h3ge : 3 ≤ D.factorization 3 := by
      rw [hexpD 3 (haqD 3 (by decide))]
      by_contra hvlt
      push_neg at hvlt
      have hDeqD' : D' = 3 ^ D'.factorization 3 * 23 ^ D'.factorization 23 := by
        have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
        rw [hSeq] at h
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
        exact h
      have hcof : w8Cofactor D 23 = 13 * 3 ^ D'.factorization 3 := by
        unfold w8Cofactor
        rw [hexpD 23 (haqD 23 (by decide))]
        nth_rewrite 1 [hDeq]
        nth_rewrite 1 [hDeqD']
        rw [show 13 * (3 ^ D'.factorization 3 * 23 ^ D'.factorization 23) =
            23 ^ D'.factorization 23 * (13 * 3 ^ D'.factorization 3) from by ring]
        exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 23 by norm_num))
      have hresb : 12 * 23 ≤ w8Cofactor D 23 :=
        hres 23 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1 13)
      rw [hcof] at hresb
      have hpow : 13 * 3 ^ D'.factorization 3 ≤ 13 * 3 ^ (3 - 1) :=
        Nat.mul_le_mul_left 13 (Nat.pow_le_pow_right (by norm_num) (by omega))
      norm_num at hpow hresb
      omega
    omega
  · -- q = 29
    exfalso
    have h3ge : 3 ≤ D.factorization 3 := by
      rw [hexpD 3 (haqD 3 (by decide))]
      by_contra hvlt
      push_neg at hvlt
      have hDeqD' : D' = 3 ^ D'.factorization 3 * 23 ^ D'.factorization 23 := by
        have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
        rw [hSeq] at h
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
        exact h
      have hcof : w8Cofactor D 23 = 29 * 3 ^ D'.factorization 3 := by
        unfold w8Cofactor
        rw [hexpD 23 (haqD 23 (by decide))]
        nth_rewrite 1 [hDeq]
        nth_rewrite 1 [hDeqD']
        rw [show 29 * (3 ^ D'.factorization 3 * 23 ^ D'.factorization 23) =
            23 ^ D'.factorization 23 * (29 * 3 ^ D'.factorization 3) from by ring]
        exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 23 by norm_num))
      have hresb : 12 * 23 ≤ w8Cofactor D 23 :=
        hres 23 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1 29)
      rw [hcof] at hresb
      have hpow : 29 * 3 ^ D'.factorization 3 ≤ 29 * 3 ^ (3 - 1) :=
        Nat.mul_le_mul_left 29 (Nat.pow_le_pow_right (by norm_num) (by omega))
      norm_num at hpow hresb
      omega
    omega

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_14_b2 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({3, 23} : Finset ℕ)) (hb3 : ¬ D.factorization 3 ≤ 1) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hqD' : ¬ q ∣ D' := fun h => hqM (dvd_trans h hD'dvdMc)
  have hvq1 : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
    intro s hs
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 23} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqPV : q ∉ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsB] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hcofDq : w8Cofactor D q = D' := by
    unfold w8Cofactor
    rw [hvq1, pow_one, hDeq]
    exact Nat.mul_div_cancel_left D' hq.pos
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 4 else if p = 5 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 5
        omega
      · show 4 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 3 ^ D'.factorization 3 * 23 ^ D'.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 23 = 5 * 3 ^ D'.factorization 3 := by
          unfold w8Cofactor
          rw [hexpD 23 (haqD 23 (by decide))]
          nth_rewrite 1 [hDeq]
          nth_rewrite 1 [hDeqD']
          rw [show 5 * (3 ^ D'.factorization 3 * 23 ^ D'.factorization 23) =
              23 ^ D'.factorization 23 * (5 * 3 ^ D'.factorization 3) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 23 by norm_num))
        have hbD' : 23 ∣ D' := (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
        have hresb : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right hbD' 5)
        rw [hcof] at hresb
        have hpow : 5 * 3 ^ D'.factorization 3 ≤ 5 * 3 ^ (4 - 1) :=
          Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at hpow hresb
        omega
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((1936 : ℚ) / 1035) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 4 else if p = 5 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({3, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 4 else if p = 5 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((1936 : ℚ) / 1035) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 9315 ≤ D := by
      have hprodle : (∏ p ∈ (insert 5 ({3, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 4 else if p = 5 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 5 ({3, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 5 ({3, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 4 else if p = 5 then 1 else if p = 23 then 1 else 1) p) = 9315 := by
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
      have h12q : 12 * 5 * 5 ≤ D := by
        have hresq : 12 * 5 ≤ D' := by
          have h1 := hres 5 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 5 * 5 = 5 * (12 * 5) := by ring
          _ ≤ 5 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({5} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({11, 17, 19} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11, 17, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11, 17, 19} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11, 17, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 17, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 17, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 5)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11, 17, 19} : Finset ℕ) ⊆ (∏ r ∈ ({11, 17, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 17, 19} : Finset ℕ), r) = 3553 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 5 ({3, 23} : Finset ℕ)) (w20Kappa 11 ({5} : Finset ℕ)) = ((26 : ℚ) / 15) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 5 ({3, 23} : Finset ℕ)) 11 = ((1 : ℚ) / 15) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3, 23} : Finset ℕ))) ×ˢ ((insert 5 ({3, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = {(3, 5)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 5 ({3, 23} : Finset ℕ)) (w20Kappa 17 ({5} : Finset ℕ)) = ((26 : ℚ) / 15) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 5 ({3, 23} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3, 23} : Finset ℕ))) ×ˢ ((insert 5 ({3, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 5 ({3, 23} : Finset ℕ)) (w20Kappa 19 ({5} : Finset ℕ)) = ((26 : ℚ) / 15) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 5 ({3, 23} : Finset ℕ)) 19 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3, 23} : Finset ℕ))) ×ˢ ((insert 5 ({3, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((1936 : ℚ) / 1035)) + (51 : ℚ) / (9315 : ℚ) ≤
        ∑ s ∈ ({11, 17, 19} : Finset ℕ), (s : ℚ) * (((1936 : ℚ) / 1035) - (w20Fprod (insert 5 ({3, 23} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({3, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (C := ({5} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 5 ({3, 23} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({3, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 4 else if p = 7 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 7
        omega
      · show 4 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 3 ^ D'.factorization 3 * 23 ^ D'.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 23 = 7 * 3 ^ D'.factorization 3 := by
          unfold w8Cofactor
          rw [hexpD 23 (haqD 23 (by decide))]
          nth_rewrite 1 [hDeq]
          nth_rewrite 1 [hDeqD']
          rw [show 7 * (3 ^ D'.factorization 3 * 23 ^ D'.factorization 23) =
              23 ^ D'.factorization 23 * (7 * 3 ^ D'.factorization 3) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 23 by norm_num))
        have hbD' : 23 ∣ D' := (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
        have hresb : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right hbD' 7)
        rw [hcof] at hresb
        have hpow : 7 * 3 ^ D'.factorization 3 ≤ 7 * 3 ^ (4 - 1) :=
          Nat.mul_le_mul_left 7 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at hpow hresb
        omega
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((7744 : ℚ) / 4347) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 4 else if p = 7 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 7 ({3, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 4 else if p = 7 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((7744 : ℚ) / 4347) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 13041 ≤ D := by
      have hprodle : (∏ p ∈ (insert 7 ({3, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 4 else if p = 7 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 7 ({3, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 7 ({3, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 4 else if p = 7 then 1 else if p = 23 then 1 else 1) p) = 13041 := by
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
      have h12q : 12 * 7 * 7 ≤ D := by
        have hresq : 12 * 7 ≤ D' := by
          have h1 := hres 7 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 7 * 7 = 7 * (12 * 7) := by ring
          _ ≤ 7 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({7} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({11, 17, 19} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11, 17, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11, 17, 19} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11, 17, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 17, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 17, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 7)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11, 17, 19} : Finset ℕ) ⊆ (∏ r ∈ ({11, 17, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 17, 19} : Finset ℕ), r) = 3553 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 7 ({3, 23} : Finset ℕ)) (w20Kappa 11 ({7} : Finset ℕ)) = ((104 : ℚ) / 63) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 7 ({3, 23} : Finset ℕ)) 11 = ((1 : ℚ) / 21) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 23} : Finset ℕ))) ×ˢ ((insert 7 ({3, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = {(3, 7)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 7 ({3, 23} : Finset ℕ)) (w20Kappa 17 ({7} : Finset ℕ)) = ((104 : ℚ) / 63) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 7 ({3, 23} : Finset ℕ)) 17 = ((1 : ℚ) / 21) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 23} : Finset ℕ))) ×ˢ ((insert 7 ({3, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 7 ({3, 23} : Finset ℕ)) (w20Kappa 19 ({7} : Finset ℕ)) = ((104 : ℚ) / 63) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 7 ({3, 23} : Finset ℕ)) 19 = ((1 : ℚ) / 21) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3, 23} : Finset ℕ))) ×ˢ ((insert 7 ({3, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 7)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((7744 : ℚ) / 4347)) + (51 : ℚ) / (13041 : ℚ) ≤
        ∑ s ∈ ({11, 17, 19} : Finset ℕ), (s : ℚ) * (((7744 : ℚ) / 4347) - (w20Fprod (insert 7 ({3, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (C := ({7} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 7 ({3, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({3, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 3 else if p = 13 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 13
        omega
      · show 3 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 3 ^ D'.factorization 3 * 23 ^ D'.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 23 = 13 * 3 ^ D'.factorization 3 := by
          unfold w8Cofactor
          rw [hexpD 23 (haqD 23 (by decide))]
          nth_rewrite 1 [hDeq]
          nth_rewrite 1 [hDeqD']
          rw [show 13 * (3 ^ D'.factorization 3 * 23 ^ D'.factorization 23) =
              23 ^ D'.factorization 23 * (13 * 3 ^ D'.factorization 3) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 23 by norm_num))
        have hbD' : 23 ∣ D' := (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
        have hresb : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right hbD' 13)
        rw [hcof] at hresb
        have hpow : 13 * 3 ^ D'.factorization 3 ≤ 13 * 3 ^ (3 - 1) :=
          Nat.mul_le_mul_left 13 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at hpow hresb
        omega
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((4480 : ℚ) / 2691) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 3 else if p = 13 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 13 ({3, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 3 else if p = 13 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((4480 : ℚ) / 2691) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 8073 ≤ D := by
      have hprodle : (∏ p ∈ (insert 13 ({3, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 3 else if p = 13 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 13 ({3, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 13 ({3, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 3 else if p = 13 then 1 else if p = 23 then 1 else 1) p) = 8073 := by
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
      have h12q : 12 * 13 * 13 ≤ D := by
        have hresq : 12 * 13 ≤ D' := by
          have h1 := hres 13 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 13 * 13 = 13 * (12 * 13) := by ring
          _ ≤ 13 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({13} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({11, 17, 19} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11, 17, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11, 17, 19} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11, 17, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 17, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 17, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 13)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11, 17, 19} : Finset ℕ) ⊆ (∏ r ∈ ({11, 17, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 17, 19} : Finset ℕ), r) = 3553 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 13 ({3, 23} : Finset ℕ)) (w20Kappa 11 ({13} : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 13 ({3, 23} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 23} : Finset ℕ))) ×ˢ ((insert 13 ({3, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 13 ({3, 23} : Finset ℕ)) (w20Kappa 17 ({13} : Finset ℕ)) = ((14 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 13 ({3, 23} : Finset ℕ)) 17 = ((1 : ℚ) / 39) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 23} : Finset ℕ))) ×ˢ ((insert 13 ({3, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 13)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 13 ({3, 23} : Finset ℕ)) (w20Kappa 19 ({13} : Finset ℕ)) = ((14 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 13 ({3, 23} : Finset ℕ)) 19 = ((1 : ℚ) / 39) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3, 23} : Finset ℕ))) ×ˢ ((insert 13 ({3, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 13)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((4480 : ℚ) / 2691)) + (51 : ℚ) / (8073 : ℚ) ≤
        ∑ s ∈ ({11, 17, 19} : Finset ℕ), (s : ℚ) * (((4480 : ℚ) / 2691) - (w20Fprod (insert 13 ({3, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (C := ({13} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 13 ({3, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({3, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 3 else if p = 23 then 1 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 29
        omega
      · show 3 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 3 ^ D'.factorization 3 * 23 ^ D'.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 23 = 29 * 3 ^ D'.factorization 3 := by
          unfold w8Cofactor
          rw [hexpD 23 (haqD 23 (by decide))]
          nth_rewrite 1 [hDeq]
          nth_rewrite 1 [hDeqD']
          rw [show 29 * (3 ^ D'.factorization 3 * 23 ^ D'.factorization 23) =
              23 ^ D'.factorization 23 * (29 * 3 ^ D'.factorization 3) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 23 by norm_num))
        have hbD' : 23 ∣ D' := (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
        have hresb : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right hbD' 29)
        rw [hcof] at hresb
        have hpow : 29 * 3 ^ D'.factorization 3 ≤ 29 * 3 ^ (3 - 1) :=
          Nat.mul_le_mul_left 29 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at hpow hresb
        omega
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((3200 : ℚ) / 2001) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 3 else if p = 23 then 1 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({3, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 3 else if p = 23 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((3200 : ℚ) / 2001) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 18009 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({3, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 3 else if p = 23 then 1 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({3, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({3, 23} : Finset ℕ)), p ^ (fun p => if p = 3 then 3 else if p = 23 then 1 else if p = 29 then 1 else 1) p) = 18009 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 10092 ≤ D := by
        have hED0 : w8Cofactor D 29 * 29 ^ D.factorization 29 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 29)
        have hres0 : 12 * 29 ≤ w8Cofactor D 29 :=
          hres 29 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 29 ^ 1 ≤ 29 ^ D.factorization 29 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 29 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 29) * 29 ^ 1 ≤ w8Cofactor D 29 * 29 ^ D.factorization 29 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 10092 = (12 * 29) * 29 ^ 1 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 29 * 29 ≤ D := by
        have hresq : 12 * 29 ≤ D' := by
          have h1 := hres 29 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 29 * 29 = 29 * (12 * 29) := by ring
          _ ≤ 29 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({29} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({11, 17, 19} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11, 17, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11, 17, 19} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11, 17, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 17, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 17, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11, 17, 19} : Finset ℕ) ⊆ (∏ r ∈ ({11, 17, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 17, 19} : Finset ℕ), r) = 3553 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({3, 23} : Finset ℕ)) (w20Kappa 11 ({29} : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({3, 23} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 23} : Finset ℕ))) ×ˢ ((insert 29 ({3, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 29 ({3, 23} : Finset ℕ)) (w20Kappa 17 ({29} : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 29 ({3, 23} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 23} : Finset ℕ))) ×ˢ ((insert 29 ({3, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 29 ({3, 23} : Finset ℕ)) (w20Kappa 19 ({29} : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 29 ({3, 23} : Finset ℕ)) 19 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3, 23} : Finset ℕ))) ×ˢ ((insert 29 ({3, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((3200 : ℚ) / 2001)) + (51 : ℚ) / (18009 : ℚ) ≤
        ∑ s ∈ ({11, 17, 19} : Finset ℕ), (s : ℚ) * (((3200 : ℚ) / 2001) - (w20Fprod (insert 29 ({3, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (C := ({29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({3, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({3, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_15 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({3} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hqD' : ¬ q ∣ D' := fun h => hqM (dvd_trans h hD'dvdMc)
  have hvq1 : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
    intro s hs
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqPV : q ∉ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsB] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hcofDq : w8Cofactor D q = D' := by
    unfold w8Cofactor
    rw [hvq1, pow_one, hDeq]
    exact Nat.mul_div_cancel_left D' hq.pos
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 4 else if p = 5 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 5
        omega
      · show 4 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 3 ^ D'.factorization 3 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 5 ≤ D' := by
          have h1 := hres 5 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 3 ^ D'.factorization 3 ≤ 3 ^ (4 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((242 : ℚ) / 135) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 4 else if p = 5 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({3} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 4 else if p = 5 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((242 : ℚ) / 135) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 2916 ≤ D := by
      have hprodle : (∏ p ∈ (insert 5 ({3} : Finset ℕ)), p ^ (fun p => if p = 3 then 4 else if p = 5 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 5 ({3} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 5 ({3} : Finset ℕ)), p ^ (fun p => if p = 3 then 4 else if p = 5 then 1 else 1) p) = 405 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 2916 ≤ D := by
        have hED0 : w8Cofactor D 3 * 3 ^ D.factorization 3 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 3)
        have hres0 : 12 * 3 ≤ w8Cofactor D 3 :=
          hres 3 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 3 ^ 4 ≤ 3 ^ D.factorization 3 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 3 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 3) * 3 ^ 4 ≤ w8Cofactor D 3 * 3 ^ D.factorization 3 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 2916 = (12 * 3) * 3 ^ 4 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 5 * 5 ≤ D := by
        have hresq : 12 * 5 ≤ D' := by
          have h1 := hres 5 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 5 * 5 = 5 * (12 * 5) := by ring
          _ ≤ 5 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({5} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({11, 17, 19, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11, 17, 19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11, 17, 19, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11, 17, 19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 17, 19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 17, 19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 5)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11, 17, 19, 23} : Finset ℕ) ⊆ (∏ r ∈ ({11, 17, 19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 17, 19, 23} : Finset ℕ), r) = 81719 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 5 ({3} : Finset ℕ)) (w20Kappa 11 ({5} : Finset ℕ)) = ((26 : ℚ) / 15) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 5 ({3} : Finset ℕ)) 11 = ((1 : ℚ) / 15) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3} : Finset ℕ))) ×ˢ ((insert 5 ({3} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = {(3, 5)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 5 ({3} : Finset ℕ)) (w20Kappa 17 ({5} : Finset ℕ)) = ((26 : ℚ) / 15) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 5 ({3} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3} : Finset ℕ))) ×ˢ ((insert 5 ({3} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 5 ({3} : Finset ℕ)) (w20Kappa 19 ({5} : Finset ℕ)) = ((26 : ℚ) / 15) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 5 ({3} : Finset ℕ)) 19 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3} : Finset ℕ))) ×ˢ ((insert 5 ({3} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 5 ({3} : Finset ℕ)) (w20Kappa 23 ({5} : Finset ℕ)) = ((26 : ℚ) / 15) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 5 ({3} : Finset ℕ)) 23 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({3} : Finset ℕ))) ×ˢ ((insert 5 ({3} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((242 : ℚ) / 135)) + (51 : ℚ) / (2916 : ℚ) ≤
        ∑ s ∈ ({11, 17, 19, 23} : Finset ℕ), (s : ℚ) * (((242 : ℚ) / 135) - (w20Fprod (insert 5 ({3} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({3} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (C := ({5} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 5 ({3} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({3} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 5 else if p = 7 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 7
        omega
      · show 5 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 3 ^ D'.factorization 3 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 7 ≤ D' := by
          have h1 := hres 7 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 3 ^ D'.factorization 3 ≤ 3 ^ (5 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((416 : ℚ) / 243) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 5 else if p = 7 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 7 ({3} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 5 else if p = 7 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((416 : ℚ) / 243) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 8748 ≤ D := by
      have hprodle : (∏ p ∈ (insert 7 ({3} : Finset ℕ)), p ^ (fun p => if p = 3 then 5 else if p = 7 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 7 ({3} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 7 ({3} : Finset ℕ)), p ^ (fun p => if p = 3 then 5 else if p = 7 then 1 else 1) p) = 1701 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 8748 ≤ D := by
        have hED0 : w8Cofactor D 3 * 3 ^ D.factorization 3 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 3)
        have hres0 : 12 * 3 ≤ w8Cofactor D 3 :=
          hres 3 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 3 ^ 5 ≤ 3 ^ D.factorization 3 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 3 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 3) * 3 ^ 5 ≤ w8Cofactor D 3 * 3 ^ D.factorization 3 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 8748 = (12 * 3) * 3 ^ 5 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 7 * 7 ≤ D := by
        have hresq : 12 * 7 ≤ D' := by
          have h1 := hres 7 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 7 * 7 = 7 * (12 * 7) := by ring
          _ ≤ 7 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({7} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({11, 17, 19, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11, 17, 19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11, 17, 19, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11, 17, 19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 17, 19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 17, 19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 7)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11, 17, 19, 23, 187, 209} : Finset ℕ) ⊆ (∏ r ∈ ({11, 17, 19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 17, 19, 23} : Finset ℕ), r) = 81719 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 7 ({3} : Finset ℕ)) (w20Kappa 11 ({7} : Finset ℕ)) = ((104 : ℚ) / 63) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 7 ({3} : Finset ℕ)) 11 = ((1 : ℚ) / 21) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3} : Finset ℕ))) ×ˢ ((insert 7 ({3} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = {(3, 7)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 7 ({3} : Finset ℕ)) (w20Kappa 17 ({7} : Finset ℕ)) = ((104 : ℚ) / 63) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 7 ({3} : Finset ℕ)) 17 = ((1 : ℚ) / 21) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3} : Finset ℕ))) ×ˢ ((insert 7 ({3} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 7)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 7 ({3} : Finset ℕ)) (w20Kappa 19 ({7} : Finset ℕ)) = ((104 : ℚ) / 63) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 7 ({3} : Finset ℕ)) 19 = ((1 : ℚ) / 21) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3} : Finset ℕ))) ×ˢ ((insert 7 ({3} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 7)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 7 ({3} : Finset ℕ)) (w20Kappa 23 ({7} : Finset ℕ)) = ((104 : ℚ) / 63) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 7 ({3} : Finset ℕ)) 23 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3} : Finset ℕ))) ×ˢ ((insert 7 ({3} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 7 ({3} : Finset ℕ)) (w20Kappa 187 ({7} : Finset ℕ)) = ((968 : ℚ) / 567) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 7 ({3} : Finset ℕ)) 187 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3} : Finset ℕ))) ×ˢ ((insert 7 ({3} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 7 ({3} : Finset ℕ)) (w20Kappa 209 ({7} : Finset ℕ)) = ((968 : ℚ) / 567) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 7 ({3} : Finset ℕ)) 209 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 7 ({3} : Finset ℕ))) ×ˢ ((insert 7 ({3} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 209 ≤ x.1 * x.2 ∧ x.1 < 209 ∧ x.2 < 209) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((416 : ℚ) / 243)) + (51 : ℚ) / (8748 : ℚ) ≤
        ∑ s ∈ ({11, 17, 19, 23, 187, 209} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 243) - (w20Fprod (insert 7 ({3} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({3} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (C := ({7} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 7 ({3} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({3} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 5 else if p = 13 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 13
        omega
      · show 5 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 3 ^ D'.factorization 3 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 13 ≤ D' := by
          have h1 := hres 13 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 3 ^ D'.factorization 3 ≤ 3 ^ (5 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((392 : ℚ) / 243) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 5 else if p = 13 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 13 ({3} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 5 else if p = 13 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((392 : ℚ) / 243) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 8748 ≤ D := by
      have hprodle : (∏ p ∈ (insert 13 ({3} : Finset ℕ)), p ^ (fun p => if p = 3 then 5 else if p = 13 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 13 ({3} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 13 ({3} : Finset ℕ)), p ^ (fun p => if p = 3 then 5 else if p = 13 then 1 else 1) p) = 3159 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 8748 ≤ D := by
        have hED0 : w8Cofactor D 3 * 3 ^ D.factorization 3 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 3)
        have hres0 : 12 * 3 ≤ w8Cofactor D 3 :=
          hres 3 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 3 ^ 5 ≤ 3 ^ D.factorization 3 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 3 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 3) * 3 ^ 5 ≤ w8Cofactor D 3 * 3 ^ D.factorization 3 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 8748 = (12 * 3) * 3 ^ 5 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 13 * 13 ≤ D := by
        have hresq : 12 * 13 ≤ D' := by
          have h1 := hres 13 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 13 * 13 = 13 * (12 * 13) := by ring
          _ ≤ 13 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({13} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({11, 17, 19, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11, 17, 19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11, 17, 19, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11, 17, 19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 17, 19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 17, 19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 13)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11, 17, 19, 23, 187, 209} : Finset ℕ) ⊆ (∏ r ∈ ({11, 17, 19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 17, 19, 23} : Finset ℕ), r) = 81719 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 13 ({3} : Finset ℕ)) (w20Kappa 11 ({13} : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 13 ({3} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3} : Finset ℕ))) ×ˢ ((insert 13 ({3} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 13 ({3} : Finset ℕ)) (w20Kappa 17 ({13} : Finset ℕ)) = ((14 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 13 ({3} : Finset ℕ)) 17 = ((1 : ℚ) / 39) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3} : Finset ℕ))) ×ˢ ((insert 13 ({3} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(3, 13)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 13 ({3} : Finset ℕ)) (w20Kappa 19 ({13} : Finset ℕ)) = ((14 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 13 ({3} : Finset ℕ)) 19 = ((1 : ℚ) / 39) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3} : Finset ℕ))) ×ˢ ((insert 13 ({3} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(3, 13)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 13 ({3} : Finset ℕ)) (w20Kappa 23 ({13} : Finset ℕ)) = ((14 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 13 ({3} : Finset ℕ)) 23 = ((1 : ℚ) / 39) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3} : Finset ℕ))) ×ˢ ((insert 13 ({3} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(3, 13)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 13 ({3} : Finset ℕ)) (w20Kappa 187 ({13} : Finset ℕ)) = ((1694 : ℚ) / 1053) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 13 ({3} : Finset ℕ)) 187 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3} : Finset ℕ))) ×ˢ ((insert 13 ({3} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 13 ({3} : Finset ℕ)) (w20Kappa 209 ({13} : Finset ℕ)) = ((1694 : ℚ) / 1053) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 13 ({3} : Finset ℕ)) 209 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({3} : Finset ℕ))) ×ˢ ((insert 13 ({3} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 209 ≤ x.1 * x.2 ∧ x.1 < 209 ∧ x.2 < 209) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((392 : ℚ) / 243)) + (51 : ℚ) / (8748 : ℚ) ≤
        ∑ s ∈ ({11, 17, 19, 23, 187, 209} : Finset ℕ), (s : ℚ) * (((392 : ℚ) / 243) - (w20Fprod (insert 13 ({3} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({3} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (C := ({13} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 13 ({3} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({3} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 3 then 6 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 29
        omega
      · show 6 ≤ D.factorization 3
        rw [hexpD 3 (haqD 3 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 3 ^ D'.factorization 3 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 29 ≤ D' := by
          have h1 := hres 29 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 3 ^ D'.factorization 3 ≤ 3 ^ (6 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((10930 : ℚ) / 7047) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 3 then 6 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({3} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 3 then 6 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((10930 : ℚ) / 7047) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 26244 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({3} : Finset ℕ)), p ^ (fun p => if p = 3 then 6 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({3} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({3} : Finset ℕ)), p ^ (fun p => if p = 3 then 6 else if p = 29 then 1 else 1) p) = 21141 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 26244 ≤ D := by
        have hED0 : w8Cofactor D 3 * 3 ^ D.factorization 3 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 3)
        have hres0 : 12 * 3 ≤ w8Cofactor D 3 :=
          hres 3 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 3 ^ 6 ≤ 3 ^ D.factorization 3 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 3 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 3) * 3 ^ 6 ≤ w8Cofactor D 3 * 3 ^ D.factorization 3 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 26244 = (12 * 3) * 3 ^ 6 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 29 * 29 ≤ D := by
        have hresq : 12 * 29 ≤ D' := by
          have h1 := hres 29 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 29 * 29 = 29 * (12 * 29) := by ring
          _ ≤ 29 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({29} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({11, 17, 19, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({11, 17, 19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({11, 17, 19, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({11, 17, 19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({11, 17, 19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({11, 17, 19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({11, 17, 19, 23, 187, 209, 253, 323, 391, 437} : Finset ℕ) ⊆ (∏ r ∈ ({11, 17, 19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({11, 17, 19, 23} : Finset ℕ), r) = 81719 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({3} : Finset ℕ)) (w20Kappa 11 ({29} : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({3} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3} : Finset ℕ))) ×ˢ ((insert 29 ({3} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 29 ({3} : Finset ℕ)) (w20Kappa 17 ({29} : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 29 ({3} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3} : Finset ℕ))) ×ˢ ((insert 29 ({3} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 29 ({3} : Finset ℕ)) (w20Kappa 19 ({29} : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 29 ({3} : Finset ℕ)) 19 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3} : Finset ℕ))) ×ˢ ((insert 29 ({3} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 29 ({3} : Finset ℕ)) (w20Kappa 23 ({29} : Finset ℕ)) = ((13 : ℚ) / 9) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 29 ({3} : Finset ℕ)) 23 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3} : Finset ℕ))) ×ˢ ((insert 29 ({3} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 29 ({3} : Finset ℕ)) (w20Kappa 187 ({29} : Finset ℕ)) = ((1210 : ℚ) / 783) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 29 ({3} : Finset ℕ)) 187 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3} : Finset ℕ))) ×ˢ ((insert 29 ({3} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 29 ({3} : Finset ℕ)) (w20Kappa 209 ({29} : Finset ℕ)) = ((1210 : ℚ) / 783) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 29 ({3} : Finset ℕ)) 209 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3} : Finset ℕ))) ×ˢ ((insert 29 ({3} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 209 ≤ x.1 * x.2 ∧ x.1 < 209 ∧ x.2 < 209) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 29 ({3} : Finset ℕ)) (w20Kappa 253 ({29} : Finset ℕ)) = ((3640 : ℚ) / 2349) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 29 ({3} : Finset ℕ)) 253 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3} : Finset ℕ))) ×ˢ ((insert 29 ({3} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 253 ≤ x.1 * x.2 ∧ x.1 < 253 ∧ x.2 < 253) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 29 ({3} : Finset ℕ)) (w20Kappa 323 ({29} : Finset ℕ)) = ((3640 : ℚ) / 2349) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 29 ({3} : Finset ℕ)) 323 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3} : Finset ℕ))) ×ˢ ((insert 29 ({3} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 323 ≤ x.1 * x.2 ∧ x.1 < 323 ∧ x.2 < 323) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 29 ({3} : Finset ℕ)) (w20Kappa 391 ({29} : Finset ℕ)) = ((3640 : ℚ) / 2349) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 29 ({3} : Finset ℕ)) 391 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3} : Finset ℕ))) ×ˢ ((insert 29 ({3} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 391 ≤ x.1 * x.2 ∧ x.1 < 391 ∧ x.2 < 391) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF9 : w20Fprod (insert 29 ({3} : Finset ℕ)) (w20Kappa 437 ({29} : Finset ℕ)) = ((3640 : ℚ) / 2349) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX9 : w20Cross2 (insert 29 ({3} : Finset ℕ)) 437 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({3} : Finset ℕ))) ×ˢ ((insert 29 ({3} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 437 ≤ x.1 * x.2 ∧ x.1 < 437 ∧ x.2 < 437) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((10930 : ℚ) / 7047)) + (51 : ℚ) / (26244 : ℚ) ≤
        ∑ s ∈ ({11, 17, 19, 23, 187, 209, 253, 323, 391, 437} : Finset ℕ), (s : ℚ) * (((10930 : ℚ) / 7047) - (w20Fprod (insert 29 ({3} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({3} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8, hF9, hX9]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (C := ({29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({3} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({3} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

end Erdos470
