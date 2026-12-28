import Erdos470.Cores21
import Mathlib.Tactic

namespace Erdos470



open Finset

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_16 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({11, 17, 19, 23} : Finset ℕ)) :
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
  have hsuppD0 : D.primeFactors = insert q ({11, 17, 19, 23} : Finset ℕ) := by rw [hsuppD, hSeq]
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
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 5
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
    have ht : ((124416 : ℚ) / 81719) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({11, 17, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((124416 : ℚ) / 81719) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 408595 ≤ D := by
      have hprodle : (∏ p ∈ (insert 5 ({11, 17, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 5 ({11, 17, 19, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 5 ({11, 17, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 408595 := by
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
    have hmissD' : ∀ r ∈ ({3} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 5)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3} : Finset ℕ) ⊆ (∏ r ∈ ({3} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3} : Finset ℕ), r) = 3 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 5 ({11, 17, 19, 23} : Finset ℕ)) (w20Kappa 3 ({5} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 5 ({11, 17, 19, 23} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({11, 17, 19, 23} : Finset ℕ))) ×ˢ ((insert 5 ({11, 17, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((124416 : ℚ) / 81719)) + (51 : ℚ) / (408595 : ℚ) ≤
        ∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (((124416 : ℚ) / 81719) - (w20Fprod (insert 5 ({11, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({11, 17, 19, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (C := ({5} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 5 ({11, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({11, 17, 19, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 7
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
    have ht : ((829440 : ℚ) / 572033) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 7 ({11, 17, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((829440 : ℚ) / 572033) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 572033 ≤ D := by
      have hprodle : (∏ p ∈ (insert 7 ({11, 17, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 7 ({11, 17, 19, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 7 ({11, 17, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 572033 := by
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
    have hmissD' : ∀ r ∈ ({3} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 7)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3} : Finset ℕ) ⊆ (∏ r ∈ ({3} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3} : Finset ℕ), r) = 3 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 7 ({11, 17, 19, 23} : Finset ℕ)) (w20Kappa 3 ({7} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 7 ({11, 17, 19, 23} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 7 ({11, 17, 19, 23} : Finset ℕ))) ×ˢ ((insert 7 ({11, 17, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((829440 : ℚ) / 572033)) + (51 : ℚ) / (572033 : ℚ) ≤
        ∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (((829440 : ℚ) / 572033) - (w20Fprod (insert 7 ({11, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({11, 17, 19, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (C := ({7} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 7 ({11, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({11, 17, 19, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 13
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
    have ht : ((1451520 : ℚ) / 1062347) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 13 ({11, 17, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((1451520 : ℚ) / 1062347) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 1062347 ≤ D := by
      have hprodle : (∏ p ∈ (insert 13 ({11, 17, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 13 ({11, 17, 19, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 13 ({11, 17, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 1062347 := by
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
    have hmissD' : ∀ r ∈ ({3} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 13)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3} : Finset ℕ) ⊆ (∏ r ∈ ({3} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3} : Finset ℕ), r) = 3 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 13 ({11, 17, 19, 23} : Finset ℕ)) (w20Kappa 3 ({13} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 13 ({11, 17, 19, 23} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({11, 17, 19, 23} : Finset ℕ))) ×ˢ ((insert 13 ({11, 17, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((1451520 : ℚ) / 1062347)) + (51 : ℚ) / (1062347 : ℚ) ≤
        ∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (((1451520 : ℚ) / 1062347) - (w20Fprod (insert 13 ({11, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({11, 17, 19, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (C := ({13} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 13 ({11, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({11, 17, 19, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 29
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
    have ht : ((3110400 : ℚ) / 2369851) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({11, 17, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((3110400 : ℚ) / 2369851) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 2369851 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({11, 17, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({11, 17, 19, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({11, 17, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p) = 2369851 := by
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
    have hmissD' : ∀ r ∈ ({3} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3} : Finset ℕ) ⊆ (∏ r ∈ ({3} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3} : Finset ℕ), r) = 3 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({11, 17, 19, 23} : Finset ℕ)) (w20Kappa 3 ({29} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({11, 17, 19, 23} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11, 17, 19, 23} : Finset ℕ))) ×ˢ ((insert 29 ({11, 17, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((3110400 : ℚ) / 2369851)) + (51 : ℚ) / (2369851 : ℚ) ≤
        ∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (((3110400 : ℚ) / 2369851) - (w20Fprod (insert 29 ({11, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({11, 17, 19, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (C := ({29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({11, 17, 19, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({11, 17, 19, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_17 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({11, 17, 19} : Finset ℕ)) :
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
  have hsuppD0 : D.primeFactors = insert q ({11, 17, 19} : Finset ℕ) := by rw [hsuppD, hSeq]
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
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 5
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
    have ht : ((5184 : ℚ) / 3553) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({11, 17, 19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((5184 : ℚ) / 3553) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 17765 ≤ D := by
      have hprodle : (∏ p ∈ (insert 5 ({11, 17, 19} : Finset ℕ)), p ^ (fun p => if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 5 ({11, 17, 19} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 5 ({11, 17, 19} : Finset ℕ)), p ^ (fun p => if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) = 17765 := by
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
    have hmissD' : ∀ r ∈ ({3, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 5)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 23, 69} : Finset ℕ) ⊆ (∏ r ∈ ({3, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 23} : Finset ℕ), r) = 69 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 5 ({11, 17, 19} : Finset ℕ)) (w20Kappa 3 ({5} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 5 ({11, 17, 19} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({11, 17, 19} : Finset ℕ))) ×ˢ ((insert 5 ({11, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 5 ({11, 17, 19} : Finset ℕ)) (w20Kappa 23 ({5} : Finset ℕ)) = ((5184 : ℚ) / 3553) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 5 ({11, 17, 19} : Finset ℕ)) 23 = ((954 : ℚ) / 17765) := by
      unfold w20Cross2
      rw [show (((insert 5 ({11, 17, 19} : Finset ℕ))) ×ˢ ((insert 5 ({11, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(11, 17), (11, 19), (17, 19), (5, 11), (5, 17), (5, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 5 ({11, 17, 19} : Finset ℕ)) (w20Kappa 69 ({5} : Finset ℕ)) = ((5184 : ℚ) / 3553) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 5 ({11, 17, 19} : Finset ℕ)) 69 = ((631 : ℚ) / 17765) := by
      unfold w20Cross2
      rw [show (((insert 5 ({11, 17, 19} : Finset ℕ))) ×ˢ ((insert 5 ({11, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = {(11, 17), (11, 19), (17, 19), (5, 17), (5, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((5184 : ℚ) / 3553)) + (51 : ℚ) / (17765 : ℚ) ≤
        ∑ s ∈ ({3, 23, 69} : Finset ℕ), (s : ℚ) * (((5184 : ℚ) / 3553) - (w20Fprod (insert 5 ({11, 17, 19} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({11, 17, 19} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (C := ({5} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 5 ({11, 17, 19} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({11, 17, 19} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 7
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
    have ht : ((34560 : ℚ) / 24871) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 7 ({11, 17, 19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((34560 : ℚ) / 24871) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 24871 ≤ D := by
      have hprodle : (∏ p ∈ (insert 7 ({11, 17, 19} : Finset ℕ)), p ^ (fun p => if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 7 ({11, 17, 19} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 7 ({11, 17, 19} : Finset ℕ)), p ^ (fun p => if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) = 24871 := by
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
    have hmissD' : ∀ r ∈ ({3, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 7)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 23, 69} : Finset ℕ) ⊆ (∏ r ∈ ({3, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 23} : Finset ℕ), r) = 69 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 7 ({11, 17, 19} : Finset ℕ)) (w20Kappa 3 ({7} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 7 ({11, 17, 19} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 7 ({11, 17, 19} : Finset ℕ))) ×ˢ ((insert 7 ({11, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 7 ({11, 17, 19} : Finset ℕ)) (w20Kappa 23 ({7} : Finset ℕ)) = ((34560 : ℚ) / 24871) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 7 ({11, 17, 19} : Finset ℕ)) 23 = ((1048 : ℚ) / 24871) := by
      unfold w20Cross2
      rw [show (((insert 7 ({11, 17, 19} : Finset ℕ))) ×ˢ ((insert 7 ({11, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(11, 17), (11, 19), (17, 19), (7, 11), (7, 17), (7, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 7 ({11, 17, 19} : Finset ℕ)) (w20Kappa 69 ({7} : Finset ℕ)) = ((34560 : ℚ) / 24871) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 7 ({11, 17, 19} : Finset ℕ)) 69 = ((1048 : ℚ) / 24871) := by
      unfold w20Cross2
      rw [show (((insert 7 ({11, 17, 19} : Finset ℕ))) ×ˢ ((insert 7 ({11, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = {(11, 17), (11, 19), (17, 19), (7, 11), (7, 17), (7, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((34560 : ℚ) / 24871)) + (51 : ℚ) / (24871 : ℚ) ≤
        ∑ s ∈ ({3, 23, 69} : Finset ℕ), (s : ℚ) * (((34560 : ℚ) / 24871) - (w20Fprod (insert 7 ({11, 17, 19} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({11, 17, 19} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (C := ({7} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 7 ({11, 17, 19} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({11, 17, 19} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 13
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
    have ht : ((60480 : ℚ) / 46189) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 13 ({11, 17, 19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((60480 : ℚ) / 46189) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 46189 ≤ D := by
      have hprodle : (∏ p ∈ (insert 13 ({11, 17, 19} : Finset ℕ)), p ^ (fun p => if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 13 ({11, 17, 19} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 13 ({11, 17, 19} : Finset ℕ)), p ^ (fun p => if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) = 46189 := by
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
    have hmissD' : ∀ r ∈ ({3, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 13)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 23, 69} : Finset ℕ) ⊆ (∏ r ∈ ({3, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 23} : Finset ℕ), r) = 69 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 13 ({11, 17, 19} : Finset ℕ)) (w20Kappa 3 ({13} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 13 ({11, 17, 19} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({11, 17, 19} : Finset ℕ))) ×ˢ ((insert 13 ({11, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 13 ({11, 17, 19} : Finset ℕ)) (w20Kappa 23 ({13} : Finset ℕ)) = ((60480 : ℚ) / 46189) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 13 ({11, 17, 19} : Finset ℕ)) 23 = ((70 : ℚ) / 2431) := by
      unfold w20Cross2
      rw [show (((insert 13 ({11, 17, 19} : Finset ℕ))) ×ˢ ((insert 13 ({11, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(11, 17), (11, 19), (11, 13), (17, 19), (13, 17), (13, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 13 ({11, 17, 19} : Finset ℕ)) (w20Kappa 69 ({13} : Finset ℕ)) = ((60480 : ℚ) / 46189) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 13 ({11, 17, 19} : Finset ℕ)) 69 = ((70 : ℚ) / 2431) := by
      unfold w20Cross2
      rw [show (((insert 13 ({11, 17, 19} : Finset ℕ))) ×ˢ ((insert 13 ({11, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = {(11, 17), (11, 19), (11, 13), (17, 19), (13, 17), (13, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((60480 : ℚ) / 46189)) + (51 : ℚ) / (46189 : ℚ) ≤
        ∑ s ∈ ({3, 23, 69} : Finset ℕ), (s : ℚ) * (((60480 : ℚ) / 46189) - (w20Fprod (insert 13 ({11, 17, 19} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({11, 17, 19} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (C := ({13} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 13 ({11, 17, 19} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({11, 17, 19} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 29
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
    have ht : ((129600 : ℚ) / 103037) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({11, 17, 19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((129600 : ℚ) / 103037) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 103037 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({11, 17, 19} : Finset ℕ)), p ^ (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({11, 17, 19} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({11, 17, 19} : Finset ℕ)), p ^ (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) p) = 103037 := by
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
    have hmissD' : ∀ r ∈ ({3, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 23, 69} : Finset ℕ) ⊆ (∏ r ∈ ({3, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 23} : Finset ℕ), r) = 69 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({11, 17, 19} : Finset ℕ)) (w20Kappa 3 ({29} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({11, 17, 19} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11, 17, 19} : Finset ℕ))) ×ˢ ((insert 29 ({11, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 29 ({11, 17, 19} : Finset ℕ)) (w20Kappa 23 ({29} : Finset ℕ)) = ((4320 : ℚ) / 3553) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 29 ({11, 17, 19} : Finset ℕ)) 23 = ((47 : ℚ) / 3553) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11, 17, 19} : Finset ℕ))) ×ˢ ((insert 29 ({11, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(11, 17), (11, 19), (17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 29 ({11, 17, 19} : Finset ℕ)) (w20Kappa 69 ({29} : Finset ℕ)) = ((129600 : ℚ) / 103037) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 29 ({11, 17, 19} : Finset ℕ)) 69 = ((2082 : ℚ) / 103037) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11, 17, 19} : Finset ℕ))) ×ˢ ((insert 29 ({11, 17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = {(11, 17), (11, 19), (11, 29), (17, 19), (17, 29), (19, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((129600 : ℚ) / 103037)) + (51 : ℚ) / (103037 : ℚ) ≤
        ∑ s ∈ ({3, 23, 69} : Finset ℕ), (s : ℚ) * (((129600 : ℚ) / 103037) - (w20Fprod (insert 29 ({11, 17, 19} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({11, 17, 19} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (C := ({29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({11, 17, 19} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({11, 17, 19} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_18 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({11, 17, 23} : Finset ℕ)) :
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
  have hsuppD0 : D.primeFactors = insert q ({11, 17, 23} : Finset ℕ) := by rw [hsuppD, hSeq]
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
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 5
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
    have ht : ((31104 : ℚ) / 21505) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({11, 17, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((31104 : ℚ) / 21505) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 21505 ≤ D := by
      have hprodle : (∏ p ∈ (insert 5 ({11, 17, 23} : Finset ℕ)), p ^ (fun p => if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 5 ({11, 17, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 5 ({11, 17, 23} : Finset ℕ)), p ^ (fun p => if p = 5 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) = 21505 := by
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
    have hmissD' : ∀ r ∈ ({3, 19} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 19} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 5)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 19, 57} : Finset ℕ) ⊆ (∏ r ∈ ({3, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 19} : Finset ℕ), r) = 57 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 5 ({11, 17, 23} : Finset ℕ)) (w20Kappa 3 ({5} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 5 ({11, 17, 23} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({11, 17, 23} : Finset ℕ))) ×ˢ ((insert 5 ({11, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 5 ({11, 17, 23} : Finset ℕ)) (w20Kappa 19 ({5} : Finset ℕ)) = ((1296 : ℚ) / 935) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 5 ({11, 17, 23} : Finset ℕ)) 19 = ((3 : ℚ) / 85) := by
      unfold w20Cross2
      rw [show (((insert 5 ({11, 17, 23} : Finset ℕ))) ×ˢ ((insert 5 ({11, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(11, 17), (5, 11), (5, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 5 ({11, 17, 23} : Finset ℕ)) (w20Kappa 57 ({5} : Finset ℕ)) = ((31104 : ℚ) / 21505) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 5 ({11, 17, 23} : Finset ℕ)) 57 = ((139 : ℚ) / 4301) := by
      unfold w20Cross2
      rw [show (((insert 5 ({11, 17, 23} : Finset ℕ))) ×ˢ ((insert 5 ({11, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = {(11, 17), (11, 23), (17, 23), (5, 17), (5, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((31104 : ℚ) / 21505)) + (51 : ℚ) / (21505 : ℚ) ≤
        ∑ s ∈ ({3, 19, 57} : Finset ℕ), (s : ℚ) * (((31104 : ℚ) / 21505) - (w20Fprod (insert 5 ({11, 17, 23} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({11, 17, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (C := ({5} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 5 ({11, 17, 23} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({11, 17, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 7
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
    have ht : ((41472 : ℚ) / 30107) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 7 ({11, 17, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((41472 : ℚ) / 30107) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 30107 ≤ D := by
      have hprodle : (∏ p ∈ (insert 7 ({11, 17, 23} : Finset ℕ)), p ^ (fun p => if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 7 ({11, 17, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 7 ({11, 17, 23} : Finset ℕ)), p ^ (fun p => if p = 7 then 1 else if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) = 30107 := by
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
    have hmissD' : ∀ r ∈ ({3, 19} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 19} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 7)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 19, 57} : Finset ℕ) ⊆ (∏ r ∈ ({3, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 19} : Finset ℕ), r) = 57 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 7 ({11, 17, 23} : Finset ℕ)) (w20Kappa 3 ({7} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 7 ({11, 17, 23} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 7 ({11, 17, 23} : Finset ℕ))) ×ˢ ((insert 7 ({11, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 7 ({11, 17, 23} : Finset ℕ)) (w20Kappa 19 ({7} : Finset ℕ)) = ((1728 : ℚ) / 1309) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 7 ({11, 17, 23} : Finset ℕ)) 19 = ((5 : ℚ) / 187) := by
      unfold w20Cross2
      rw [show (((insert 7 ({11, 17, 23} : Finset ℕ))) ×ˢ ((insert 7 ({11, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(11, 17), (7, 11), (7, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 7 ({11, 17, 23} : Finset ℕ)) (w20Kappa 57 ({7} : Finset ℕ)) = ((41472 : ℚ) / 30107) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 7 ({11, 17, 23} : Finset ℕ)) 57 = ((108 : ℚ) / 2737) := by
      unfold w20Cross2
      rw [show (((insert 7 ({11, 17, 23} : Finset ℕ))) ×ˢ ((insert 7 ({11, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = {(11, 17), (11, 23), (17, 23), (7, 11), (7, 17), (7, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((41472 : ℚ) / 30107)) + (51 : ℚ) / (30107 : ℚ) ≤
        ∑ s ∈ ({3, 19, 57} : Finset ℕ), (s : ℚ) * (((41472 : ℚ) / 30107) - (w20Fprod (insert 7 ({11, 17, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({11, 17, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (C := ({7} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 7 ({11, 17, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({11, 17, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 13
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
    have ht : ((72576 : ℚ) / 55913) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 13 ({11, 17, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((72576 : ℚ) / 55913) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 55913 ≤ D := by
      have hprodle : (∏ p ∈ (insert 13 ({11, 17, 23} : Finset ℕ)), p ^ (fun p => if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 13 ({11, 17, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 13 ({11, 17, 23} : Finset ℕ)), p ^ (fun p => if p = 11 then 1 else if p = 13 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) = 55913 := by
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
    have hmissD' : ∀ r ∈ ({3, 19} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 19} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 13)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 19, 57} : Finset ℕ) ⊆ (∏ r ∈ ({3, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 19} : Finset ℕ), r) = 57 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 13 ({11, 17, 23} : Finset ℕ)) (w20Kappa 3 ({13} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 13 ({11, 17, 23} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({11, 17, 23} : Finset ℕ))) ×ˢ ((insert 13 ({11, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 13 ({11, 17, 23} : Finset ℕ)) (w20Kappa 19 ({13} : Finset ℕ)) = ((3024 : ℚ) / 2431) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 13 ({11, 17, 23} : Finset ℕ)) 19 = ((41 : ℚ) / 2431) := by
      unfold w20Cross2
      rw [show (((insert 13 ({11, 17, 23} : Finset ℕ))) ×ˢ ((insert 13 ({11, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(11, 17), (11, 13), (13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 13 ({11, 17, 23} : Finset ℕ)) (w20Kappa 57 ({13} : Finset ℕ)) = ((72576 : ℚ) / 55913) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 13 ({11, 17, 23} : Finset ℕ)) 57 = ((1494 : ℚ) / 55913) := by
      unfold w20Cross2
      rw [show (((insert 13 ({11, 17, 23} : Finset ℕ))) ×ˢ ((insert 13 ({11, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = {(11, 17), (11, 23), (11, 13), (17, 23), (13, 17), (13, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((72576 : ℚ) / 55913)) + (51 : ℚ) / (55913 : ℚ) ≤
        ∑ s ∈ ({3, 19, 57} : Finset ℕ), (s : ℚ) * (((72576 : ℚ) / 55913) - (w20Fprod (insert 13 ({11, 17, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({11, 17, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (C := ({13} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 13 ({11, 17, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({11, 17, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 29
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
    have ht : ((155520 : ℚ) / 124729) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({11, 17, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((155520 : ℚ) / 124729) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 124729 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({11, 17, 23} : Finset ℕ)), p ^ (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({11, 17, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({11, 17, 23} : Finset ℕ)), p ^ (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p) = 124729 := by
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
    have hmissD' : ∀ r ∈ ({3, 19} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 19} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 19, 57} : Finset ℕ) ⊆ (∏ r ∈ ({3, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 19} : Finset ℕ), r) = 57 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({11, 17, 23} : Finset ℕ)) (w20Kappa 3 ({29} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({11, 17, 23} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11, 17, 23} : Finset ℕ))) ×ˢ ((insert 29 ({11, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 29 ({11, 17, 23} : Finset ℕ)) (w20Kappa 19 ({29} : Finset ℕ)) = ((216 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 29 ({11, 17, 23} : Finset ℕ)) 19 = ((1 : ℚ) / 187) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11, 17, 23} : Finset ℕ))) ×ˢ ((insert 29 ({11, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 29 ({11, 17, 23} : Finset ℕ)) (w20Kappa 57 ({29} : Finset ℕ)) = ((155520 : ℚ) / 124729) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 29 ({11, 17, 23} : Finset ℕ)) 57 = ((210 : ℚ) / 11339) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11, 17, 23} : Finset ℕ))) ×ˢ ((insert 29 ({11, 17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = {(11, 17), (11, 23), (11, 29), (17, 23), (17, 29), (23, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((155520 : ℚ) / 124729)) + (51 : ℚ) / (124729 : ℚ) ≤
        ∑ s ∈ ({3, 19, 57} : Finset ℕ), (s : ℚ) * (((155520 : ℚ) / 124729) - (w20Fprod (insert 29 ({11, 17, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({11, 17, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (C := ({29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({11, 17, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({11, 17, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_19 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({11, 17} : Finset ℕ)) :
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
  have hsuppD0 : D.primeFactors = insert q ({11, 17} : Finset ℕ) := by rw [hsuppD, hSeq]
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
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 5 then 1 else if p = 11 then 2 else if p = 17 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 5
        omega
      · show 2 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 11 ^ D'.factorization 11 * 17 ^ D'.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 17 = 5 * 11 ^ D'.factorization 11 := by
          unfold w8Cofactor
          rw [hexpD 17 (haqD 17 (by decide))]
          nth_rewrite 1 [hDeq]
          nth_rewrite 1 [hDeqD']
          rw [show 5 * (11 ^ D'.factorization 11 * 17 ^ D'.factorization 17) =
              17 ^ D'.factorization 17 * (5 * 11 ^ D'.factorization 11) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 17 by norm_num))
        have hbD' : 17 ∣ D' := (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
        have hresb : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right hbD' 5)
        rw [hcof] at hresb
        have hpow : 5 * 11 ^ D'.factorization 11 ≤ 5 * 11 ^ (2 - 1) :=
          Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 11 ^ D'.factorization 11 * 17 ^ D'.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 11 = 5 * 17 ^ D'.factorization 17 := by
          unfold w8Cofactor
          rw [hexpD 11 (haqD 11 (by decide))]
          nth_rewrite 1 [hDeq]
          nth_rewrite 1 [hDeqD']
          rw [show 5 * (11 ^ D'.factorization 11 * 17 ^ D'.factorization 17) =
              11 ^ D'.factorization 11 * (5 * 17 ^ D'.factorization 17) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 11 by norm_num))
        have hbD' : 11 ∣ D' := (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
        have hresb : 12 * 11 ≤ w8Cofactor D 11 :=
          hres 11 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right hbD' 5)
        rw [hcof] at hresb
        have hpow : 5 * 17 ^ D'.factorization 17 ≤ 5 * 17 ^ (2 - 1) :=
          Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at hpow hresb
        omega
    have ht : ((244986 : ℚ) / 174845) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 5 then 1 else if p = 11 then 2 else if p = 17 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({11, 17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 5 then 1 else if p = 11 then 2 else if p = 17 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((244986 : ℚ) / 174845) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 174845 ≤ D := by
      have hprodle : (∏ p ∈ (insert 5 ({11, 17} : Finset ℕ)), p ^ (fun p => if p = 5 then 1 else if p = 11 then 2 else if p = 17 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 5 ({11, 17} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 5 ({11, 17} : Finset ℕ)), p ^ (fun p => if p = 5 then 1 else if p = 11 then 2 else if p = 17 then 2 else 1) p) = 174845 := by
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
    have hmissD' : ∀ r ∈ ({3, 19, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 19, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 5)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 19, 23, 57, 69} : Finset ℕ) ⊆ (∏ r ∈ ({3, 19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 19, 23} : Finset ℕ), r) = 1311 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 5 ({11, 17} : Finset ℕ)) (w20Kappa 3 ({5} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 5 ({11, 17} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({11, 17} : Finset ℕ))) ×ˢ ((insert 5 ({11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 5 ({11, 17} : Finset ℕ)) (w20Kappa 19 ({5} : Finset ℕ)) = ((1296 : ℚ) / 935) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 5 ({11, 17} : Finset ℕ)) 19 = ((3 : ℚ) / 85) := by
      unfold w20Cross2
      rw [show (((insert 5 ({11, 17} : Finset ℕ))) ×ˢ ((insert 5 ({11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(11, 17), (5, 11), (5, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 5 ({11, 17} : Finset ℕ)) (w20Kappa 23 ({5} : Finset ℕ)) = ((1296 : ℚ) / 935) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 5 ({11, 17} : Finset ℕ)) 23 = ((3 : ℚ) / 85) := by
      unfold w20Cross2
      rw [show (((insert 5 ({11, 17} : Finset ℕ))) ×ˢ ((insert 5 ({11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(11, 17), (5, 11), (5, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 5 ({11, 17} : Finset ℕ)) (w20Kappa 57 ({5} : Finset ℕ)) = ((1296 : ℚ) / 935) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 5 ({11, 17} : Finset ℕ)) 57 = ((16 : ℚ) / 935) := by
      unfold w20Cross2
      rw [show (((insert 5 ({11, 17} : Finset ℕ))) ×ˢ ((insert 5 ({11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = {(11, 17), (5, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 5 ({11, 17} : Finset ℕ)) (w20Kappa 69 ({5} : Finset ℕ)) = ((1296 : ℚ) / 935) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 5 ({11, 17} : Finset ℕ)) 69 = ((16 : ℚ) / 935) := by
      unfold w20Cross2
      rw [show (((insert 5 ({11, 17} : Finset ℕ))) ×ˢ ((insert 5 ({11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = {(11, 17), (5, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((244986 : ℚ) / 174845)) + (51 : ℚ) / (174845 : ℚ) ≤
        ∑ s ∈ ({3, 19, 23, 57, 69} : Finset ℕ), (s : ℚ) * (((244986 : ℚ) / 174845) - (w20Fprod (insert 5 ({11, 17} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({11, 17} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (C := ({5} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 5 ({11, 17} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({11, 17} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 7 then 1 else if p = 11 then 2 else if p = 17 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 7
        omega
      · show 2 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 11 ^ D'.factorization 11 * 17 ^ D'.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 17 = 7 * 11 ^ D'.factorization 11 := by
          unfold w8Cofactor
          rw [hexpD 17 (haqD 17 (by decide))]
          nth_rewrite 1 [hDeq]
          nth_rewrite 1 [hDeqD']
          rw [show 7 * (11 ^ D'.factorization 11 * 17 ^ D'.factorization 17) =
              17 ^ D'.factorization 17 * (7 * 11 ^ D'.factorization 11) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 17 by norm_num))
        have hbD' : 17 ∣ D' := (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
        have hresb : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right hbD' 7)
        rw [hcof] at hresb
        have hpow : 7 * 11 ^ D'.factorization 11 ≤ 7 * 11 ^ (2 - 1) :=
          Nat.mul_le_mul_left 7 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 11 ^ D'.factorization 11 * 17 ^ D'.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 11 = 7 * 17 ^ D'.factorization 17 := by
          unfold w8Cofactor
          rw [hexpD 11 (haqD 11 (by decide))]
          nth_rewrite 1 [hDeq]
          nth_rewrite 1 [hDeqD']
          rw [show 7 * (11 ^ D'.factorization 11 * 17 ^ D'.factorization 17) =
              11 ^ D'.factorization 11 * (7 * 17 ^ D'.factorization 17) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 11 by norm_num))
        have hbD' : 11 ∣ D' := (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
        have hresb : 12 * 11 ≤ w8Cofactor D 11 :=
          hres 11 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right hbD' 7)
        rw [hcof] at hresb
        have hpow : 7 * 17 ^ D'.factorization 17 ≤ 7 * 17 ^ (2 - 1) :=
          Nat.mul_le_mul_left 7 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at hpow hresb
        omega
    have ht : ((46664 : ℚ) / 34969) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 7 then 1 else if p = 11 then 2 else if p = 17 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 7 ({11, 17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 7 then 1 else if p = 11 then 2 else if p = 17 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((46664 : ℚ) / 34969) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 244783 ≤ D := by
      have hprodle : (∏ p ∈ (insert 7 ({11, 17} : Finset ℕ)), p ^ (fun p => if p = 7 then 1 else if p = 11 then 2 else if p = 17 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 7 ({11, 17} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 7 ({11, 17} : Finset ℕ)), p ^ (fun p => if p = 7 then 1 else if p = 11 then 2 else if p = 17 then 2 else 1) p) = 244783 := by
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
    have hmissD' : ∀ r ∈ ({3, 19, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 19, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 7)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 19, 23, 57, 69} : Finset ℕ) ⊆ (∏ r ∈ ({3, 19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 19, 23} : Finset ℕ), r) = 1311 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 7 ({11, 17} : Finset ℕ)) (w20Kappa 3 ({7} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 7 ({11, 17} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 7 ({11, 17} : Finset ℕ))) ×ˢ ((insert 7 ({11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 7 ({11, 17} : Finset ℕ)) (w20Kappa 19 ({7} : Finset ℕ)) = ((1728 : ℚ) / 1309) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 7 ({11, 17} : Finset ℕ)) 19 = ((5 : ℚ) / 187) := by
      unfold w20Cross2
      rw [show (((insert 7 ({11, 17} : Finset ℕ))) ×ˢ ((insert 7 ({11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(11, 17), (7, 11), (7, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 7 ({11, 17} : Finset ℕ)) (w20Kappa 23 ({7} : Finset ℕ)) = ((1728 : ℚ) / 1309) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 7 ({11, 17} : Finset ℕ)) 23 = ((5 : ℚ) / 187) := by
      unfold w20Cross2
      rw [show (((insert 7 ({11, 17} : Finset ℕ))) ×ˢ ((insert 7 ({11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(11, 17), (7, 11), (7, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 7 ({11, 17} : Finset ℕ)) (w20Kappa 57 ({7} : Finset ℕ)) = ((1728 : ℚ) / 1309) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 7 ({11, 17} : Finset ℕ)) 57 = ((5 : ℚ) / 187) := by
      unfold w20Cross2
      rw [show (((insert 7 ({11, 17} : Finset ℕ))) ×ˢ ((insert 7 ({11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = {(11, 17), (7, 11), (7, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 7 ({11, 17} : Finset ℕ)) (w20Kappa 69 ({7} : Finset ℕ)) = ((1728 : ℚ) / 1309) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 7 ({11, 17} : Finset ℕ)) 69 = ((5 : ℚ) / 187) := by
      unfold w20Cross2
      rw [show (((insert 7 ({11, 17} : Finset ℕ))) ×ˢ ((insert 7 ({11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = {(11, 17), (7, 11), (7, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((46664 : ℚ) / 34969)) + (51 : ℚ) / (244783 : ℚ) ≤
        ∑ s ∈ ({3, 19, 23, 57, 69} : Finset ℕ), (s : ℚ) * (((46664 : ℚ) / 34969) - (w20Fprod (insert 7 ({11, 17} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({11, 17} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (C := ({7} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 7 ({11, 17} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({11, 17} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 2 else if p = 13 then 1 else if p = 17 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 13
        omega
      · show 2 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 11 ^ D'.factorization 11 * 17 ^ D'.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 17 = 13 * 11 ^ D'.factorization 11 := by
          unfold w8Cofactor
          rw [hexpD 17 (haqD 17 (by decide))]
          nth_rewrite 1 [hDeq]
          nth_rewrite 1 [hDeqD']
          rw [show 13 * (11 ^ D'.factorization 11 * 17 ^ D'.factorization 17) =
              17 ^ D'.factorization 17 * (13 * 11 ^ D'.factorization 11) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 17 by norm_num))
        have hbD' : 17 ∣ D' := (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
        have hresb : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right hbD' 13)
        rw [hcof] at hresb
        have hpow : 13 * 11 ^ D'.factorization 11 ≤ 13 * 11 ^ (2 - 1) :=
          Nat.mul_le_mul_left 13 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at hpow hresb
        omega
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((33516 : ℚ) / 26741) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 2 else if p = 13 then 1 else if p = 17 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 13 ({11, 17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 11 then 2 else if p = 13 then 1 else if p = 17 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((33516 : ℚ) / 26741) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 26741 ≤ D := by
      have hprodle : (∏ p ∈ (insert 13 ({11, 17} : Finset ℕ)), p ^ (fun p => if p = 11 then 2 else if p = 13 then 1 else if p = 17 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 13 ({11, 17} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 13 ({11, 17} : Finset ℕ)), p ^ (fun p => if p = 11 then 2 else if p = 13 then 1 else if p = 17 then 1 else 1) p) = 26741 := by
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
    have hmissD' : ∀ r ∈ ({3, 19, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 19, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 13)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 19, 23, 57, 69} : Finset ℕ) ⊆ (∏ r ∈ ({3, 19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 19, 23} : Finset ℕ), r) = 1311 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 13 ({11, 17} : Finset ℕ)) (w20Kappa 3 ({13} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 13 ({11, 17} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({11, 17} : Finset ℕ))) ×ˢ ((insert 13 ({11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 13 ({11, 17} : Finset ℕ)) (w20Kappa 19 ({13} : Finset ℕ)) = ((3024 : ℚ) / 2431) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 13 ({11, 17} : Finset ℕ)) 19 = ((41 : ℚ) / 2431) := by
      unfold w20Cross2
      rw [show (((insert 13 ({11, 17} : Finset ℕ))) ×ˢ ((insert 13 ({11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(11, 17), (11, 13), (13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 13 ({11, 17} : Finset ℕ)) (w20Kappa 23 ({13} : Finset ℕ)) = ((3024 : ℚ) / 2431) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 13 ({11, 17} : Finset ℕ)) 23 = ((41 : ℚ) / 2431) := by
      unfold w20Cross2
      rw [show (((insert 13 ({11, 17} : Finset ℕ))) ×ˢ ((insert 13 ({11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(11, 17), (11, 13), (13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 13 ({11, 17} : Finset ℕ)) (w20Kappa 57 ({13} : Finset ℕ)) = ((3024 : ℚ) / 2431) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 13 ({11, 17} : Finset ℕ)) 57 = ((41 : ℚ) / 2431) := by
      unfold w20Cross2
      rw [show (((insert 13 ({11, 17} : Finset ℕ))) ×ˢ ((insert 13 ({11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = {(11, 17), (11, 13), (13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 13 ({11, 17} : Finset ℕ)) (w20Kappa 69 ({13} : Finset ℕ)) = ((3024 : ℚ) / 2431) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 13 ({11, 17} : Finset ℕ)) 69 = ((41 : ℚ) / 2431) := by
      unfold w20Cross2
      rw [show (((insert 13 ({11, 17} : Finset ℕ))) ×ˢ ((insert 13 ({11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = {(11, 17), (11, 13), (13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((33516 : ℚ) / 26741)) + (51 : ℚ) / (26741 : ℚ) ≤
        ∑ s ∈ ({3, 19, 23, 57, 69} : Finset ℕ), (s : ℚ) * (((33516 : ℚ) / 26741) - (w20Fprod (insert 13 ({11, 17} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({11, 17} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (C := ({13} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 13 ({11, 17} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({11, 17} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 29
        omega
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((6480 : ℚ) / 5423) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({11, 17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((6480 : ℚ) / 5423) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 10092 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({11, 17} : Finset ℕ)), p ^ (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({11, 17} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({11, 17} : Finset ℕ)), p ^ (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 29 then 1 else 1) p) = 5423 := by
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
    have hmissD' : ∀ r ∈ ({3, 19, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 19, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 19, 23, 57, 69} : Finset ℕ) ⊆ (∏ r ∈ ({3, 19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 19, 23} : Finset ℕ), r) = 1311 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({11, 17} : Finset ℕ)) (w20Kappa 3 ({29} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({11, 17} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11, 17} : Finset ℕ))) ×ˢ ((insert 29 ({11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 29 ({11, 17} : Finset ℕ)) (w20Kappa 19 ({29} : Finset ℕ)) = ((216 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 29 ({11, 17} : Finset ℕ)) 19 = ((1 : ℚ) / 187) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11, 17} : Finset ℕ))) ×ˢ ((insert 29 ({11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 29 ({11, 17} : Finset ℕ)) (w20Kappa 23 ({29} : Finset ℕ)) = ((216 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 29 ({11, 17} : Finset ℕ)) 23 = ((1 : ℚ) / 187) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11, 17} : Finset ℕ))) ×ˢ ((insert 29 ({11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 29 ({11, 17} : Finset ℕ)) (w20Kappa 57 ({29} : Finset ℕ)) = ((6480 : ℚ) / 5423) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 29 ({11, 17} : Finset ℕ)) 57 = ((57 : ℚ) / 5423) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11, 17} : Finset ℕ))) ×ˢ ((insert 29 ({11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = {(11, 17), (11, 29), (17, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 29 ({11, 17} : Finset ℕ)) (w20Kappa 69 ({29} : Finset ℕ)) = ((6480 : ℚ) / 5423) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 29 ({11, 17} : Finset ℕ)) 69 = ((57 : ℚ) / 5423) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11, 17} : Finset ℕ))) ×ˢ ((insert 29 ({11, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = {(11, 17), (11, 29), (17, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((6480 : ℚ) / 5423)) + (51 : ℚ) / (10092 : ℚ) ≤
        ∑ s ∈ ({3, 19, 23, 57, 69} : Finset ℕ), (s : ℚ) * (((6480 : ℚ) / 5423) - (w20Fprod (insert 29 ({11, 17} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({11, 17} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (C := ({29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({11, 17} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({11, 17} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_20 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({11, 19, 23} : Finset ℕ)) :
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
  have hsuppD0 : D.primeFactors = insert q ({11, 19, 23} : Finset ℕ) := by rw [hsuppD, hSeq]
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
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 5 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 5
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
    have ht : ((6912 : ℚ) / 4807) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 5 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({11, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 5 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((6912 : ℚ) / 4807) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 24035 ≤ D := by
      have hprodle : (∏ p ∈ (insert 5 ({11, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 5 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 5 ({11, 19, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 5 ({11, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 5 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 24035 := by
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
    have hmissD' : ∀ r ∈ ({3, 17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 5)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 17, 51} : Finset ℕ) ⊆ (∏ r ∈ ({3, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 17} : Finset ℕ), r) = 51 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 5 ({11, 19, 23} : Finset ℕ)) (w20Kappa 3 ({5} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 5 ({11, 19, 23} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({11, 19, 23} : Finset ℕ))) ×ˢ ((insert 5 ({11, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 5 ({11, 19, 23} : Finset ℕ)) (w20Kappa 17 ({5} : Finset ℕ)) = ((72 : ℚ) / 55) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 5 ({11, 19, 23} : Finset ℕ)) 17 = ((1 : ℚ) / 55) := by
      unfold w20Cross2
      rw [show (((insert 5 ({11, 19, 23} : Finset ℕ))) ×ˢ ((insert 5 ({11, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(5, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 5 ({11, 19, 23} : Finset ℕ)) (w20Kappa 51 ({5} : Finset ℕ)) = ((6912 : ℚ) / 4807) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 5 ({11, 19, 23} : Finset ℕ)) 51 = ((1164 : ℚ) / 24035) := by
      unfold w20Cross2
      rw [show (((insert 5 ({11, 19, 23} : Finset ℕ))) ×ˢ ((insert 5 ({11, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(11, 19), (11, 23), (19, 23), (5, 11), (5, 19), (5, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((6912 : ℚ) / 4807)) + (51 : ℚ) / (24035 : ℚ) ≤
        ∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((6912 : ℚ) / 4807) - (w20Fprod (insert 5 ({11, 19, 23} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({11, 19, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (C := ({5} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 5 ({11, 19, 23} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({11, 19, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 7 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 7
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
    have ht : ((46080 : ℚ) / 33649) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 7 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 7 ({11, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 7 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((46080 : ℚ) / 33649) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 33649 ≤ D := by
      have hprodle : (∏ p ∈ (insert 7 ({11, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 7 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 7 ({11, 19, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 7 ({11, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 7 then 1 else if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 33649 := by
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
    have hmissD' : ∀ r ∈ ({3, 17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 7)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 17, 51} : Finset ℕ) ⊆ (∏ r ∈ ({3, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 17} : Finset ℕ), r) = 51 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 7 ({11, 19, 23} : Finset ℕ)) (w20Kappa 3 ({7} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 7 ({11, 19, 23} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 7 ({11, 19, 23} : Finset ℕ))) ×ˢ ((insert 7 ({11, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 7 ({11, 19, 23} : Finset ℕ)) (w20Kappa 17 ({7} : Finset ℕ)) = ((96 : ℚ) / 77) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 7 ({11, 19, 23} : Finset ℕ)) 17 = ((1 : ℚ) / 77) := by
      unfold w20Cross2
      rw [show (((insert 7 ({11, 19, 23} : Finset ℕ))) ×ˢ ((insert 7 ({11, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(7, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 7 ({11, 19, 23} : Finset ℕ)) (w20Kappa 51 ({7} : Finset ℕ)) = ((46080 : ℚ) / 33649) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 7 ({11, 19, 23} : Finset ℕ)) 51 = ((1270 : ℚ) / 33649) := by
      unfold w20Cross2
      rw [show (((insert 7 ({11, 19, 23} : Finset ℕ))) ×ˢ ((insert 7 ({11, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(11, 19), (11, 23), (19, 23), (7, 11), (7, 19), (7, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((46080 : ℚ) / 33649)) + (51 : ℚ) / (33649 : ℚ) ≤
        ∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((46080 : ℚ) / 33649) - (w20Fprod (insert 7 ({11, 19, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({11, 19, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (C := ({7} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 7 ({11, 19, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({11, 19, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 1 else if p = 13 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 13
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
    have ht : ((80640 : ℚ) / 62491) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 1 else if p = 13 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 13 ({11, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 11 then 1 else if p = 13 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((80640 : ℚ) / 62491) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 62491 ≤ D := by
      have hprodle : (∏ p ∈ (insert 13 ({11, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 11 then 1 else if p = 13 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 13 ({11, 19, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 13 ({11, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 11 then 1 else if p = 13 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 62491 := by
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
    have hmissD' : ∀ r ∈ ({3, 17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 13)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 17, 51} : Finset ℕ) ⊆ (∏ r ∈ ({3, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 17} : Finset ℕ), r) = 51 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 13 ({11, 19, 23} : Finset ℕ)) (w20Kappa 3 ({13} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 13 ({11, 19, 23} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({11, 19, 23} : Finset ℕ))) ×ˢ ((insert 13 ({11, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 13 ({11, 19, 23} : Finset ℕ)) (w20Kappa 17 ({13} : Finset ℕ)) = ((168 : ℚ) / 143) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 13 ({11, 19, 23} : Finset ℕ)) 17 = ((1 : ℚ) / 143) := by
      unfold w20Cross2
      rw [show (((insert 13 ({11, 19, 23} : Finset ℕ))) ×ˢ ((insert 13 ({11, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(11, 13)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 13 ({11, 19, 23} : Finset ℕ)) (w20Kappa 51 ({13} : Finset ℕ)) = ((80640 : ℚ) / 62491) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 13 ({11, 19, 23} : Finset ℕ)) 51 = ((1588 : ℚ) / 62491) := by
      unfold w20Cross2
      rw [show (((insert 13 ({11, 19, 23} : Finset ℕ))) ×ˢ ((insert 13 ({11, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(11, 19), (11, 23), (11, 13), (19, 23), (13, 19), (13, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((80640 : ℚ) / 62491)) + (51 : ℚ) / (62491 : ℚ) ≤
        ∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((80640 : ℚ) / 62491) - (w20Fprod (insert 13 ({11, 19, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({11, 19, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (C := ({13} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 13 ({11, 19, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({11, 19, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 29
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
    have ht : ((172800 : ℚ) / 139403) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({11, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((172800 : ℚ) / 139403) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 139403 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({11, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({11, 19, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({11, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p) = 139403 := by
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
    have hmissD' : ∀ r ∈ ({3, 17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 17, 51} : Finset ℕ) ⊆ (∏ r ∈ ({3, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 17} : Finset ℕ), r) = 51 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({11, 19, 23} : Finset ℕ)) (w20Kappa 3 ({29} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({11, 19, 23} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11, 19, 23} : Finset ℕ))) ×ˢ ((insert 29 ({11, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 29 ({11, 19, 23} : Finset ℕ)) (w20Kappa 17 ({29} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 29 ({11, 19, 23} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11, 19, 23} : Finset ℕ))) ×ˢ ((insert 29 ({11, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 29 ({11, 19, 23} : Finset ℕ)) (w20Kappa 51 ({29} : Finset ℕ)) = ((172800 : ℚ) / 139403) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 29 ({11, 19, 23} : Finset ℕ)) 51 = ((84 : ℚ) / 4807) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11, 19, 23} : Finset ℕ))) ×ˢ ((insert 29 ({11, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(11, 19), (11, 23), (11, 29), (19, 23), (19, 29), (23, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((172800 : ℚ) / 139403)) + (51 : ℚ) / (139403 : ℚ) ≤
        ∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((172800 : ℚ) / 139403) - (w20Fprod (insert 29 ({11, 19, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({11, 19, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (C := ({29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({11, 19, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({11, 19, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_21 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({11, 19} : Finset ℕ)) :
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
  have hsuppD0 : D.primeFactors = insert q ({11, 19} : Finset ℕ) := by rw [hsuppD, hSeq]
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
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 5 then 1 else if p = 11 then 2 else if p = 19 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 5
        omega
      · show 2 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 11 ^ D'.factorization 11 * 19 ^ D'.factorization 19 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 19 = 5 * 11 ^ D'.factorization 11 := by
          unfold w8Cofactor
          rw [hexpD 19 (haqD 19 (by decide))]
          nth_rewrite 1 [hDeq]
          nth_rewrite 1 [hDeqD']
          rw [show 5 * (11 ^ D'.factorization 11 * 19 ^ D'.factorization 19) =
              19 ^ D'.factorization 19 * (5 * 11 ^ D'.factorization 11) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 19 by norm_num))
        have hbD' : 19 ∣ D' := (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
        have hresb : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right hbD' 5)
        rw [hcof] at hresb
        have hpow : 5 * 11 ^ D'.factorization 11 ≤ 5 * 11 ^ (2 - 1) :=
          Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 11 ^ D'.factorization 11 * 19 ^ D'.factorization 19 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 11 = 5 * 19 ^ D'.factorization 19 := by
          unfold w8Cofactor
          rw [hexpD 11 (haqD 11 (by decide))]
          nth_rewrite 1 [hDeq]
          nth_rewrite 1 [hDeqD']
          rw [show 5 * (11 ^ D'.factorization 11 * 19 ^ D'.factorization 19) =
              11 ^ D'.factorization 11 * (5 * 19 ^ D'.factorization 19) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 11 by norm_num))
        have hbD' : 11 ∣ D' := (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
        have hresb : 12 * 11 ≤ w8Cofactor D 11 :=
          hres 11 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right hbD' 5)
        rw [hcof] at hresb
        have hpow : 5 * 19 ^ D'.factorization 19 ≤ 5 * 19 ^ (2 - 1) :=
          Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at hpow hresb
        omega
    have ht : ((16002 : ℚ) / 11495) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 5 then 1 else if p = 11 then 2 else if p = 19 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({11, 19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 5 then 1 else if p = 11 then 2 else if p = 19 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((16002 : ℚ) / 11495) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 218405 ≤ D := by
      have hprodle : (∏ p ∈ (insert 5 ({11, 19} : Finset ℕ)), p ^ (fun p => if p = 5 then 1 else if p = 11 then 2 else if p = 19 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 5 ({11, 19} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 5 ({11, 19} : Finset ℕ)), p ^ (fun p => if p = 5 then 1 else if p = 11 then 2 else if p = 19 then 2 else 1) p) = 218405 := by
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
    have hmissD' : ∀ r ∈ ({3, 17, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 17, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 17, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 17, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 17, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 17, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 5)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 17, 23, 51, 69} : Finset ℕ) ⊆ (∏ r ∈ ({3, 17, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 17, 23} : Finset ℕ), r) = 1173 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 5 ({11, 19} : Finset ℕ)) (w20Kappa 3 ({5} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 5 ({11, 19} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({11, 19} : Finset ℕ))) ×ˢ ((insert 5 ({11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 5 ({11, 19} : Finset ℕ)) (w20Kappa 17 ({5} : Finset ℕ)) = ((72 : ℚ) / 55) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 5 ({11, 19} : Finset ℕ)) 17 = ((1 : ℚ) / 55) := by
      unfold w20Cross2
      rw [show (((insert 5 ({11, 19} : Finset ℕ))) ×ˢ ((insert 5 ({11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(5, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 5 ({11, 19} : Finset ℕ)) (w20Kappa 23 ({5} : Finset ℕ)) = ((288 : ℚ) / 209) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 5 ({11, 19} : Finset ℕ)) 23 = ((7 : ℚ) / 209) := by
      unfold w20Cross2
      rw [show (((insert 5 ({11, 19} : Finset ℕ))) ×ˢ ((insert 5 ({11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(11, 19), (5, 11), (5, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 5 ({11, 19} : Finset ℕ)) (w20Kappa 51 ({5} : Finset ℕ)) = ((288 : ℚ) / 209) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 5 ({11, 19} : Finset ℕ)) 51 = ((7 : ℚ) / 209) := by
      unfold w20Cross2
      rw [show (((insert 5 ({11, 19} : Finset ℕ))) ×ˢ ((insert 5 ({11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(11, 19), (5, 11), (5, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 5 ({11, 19} : Finset ℕ)) (w20Kappa 69 ({5} : Finset ℕ)) = ((288 : ℚ) / 209) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 5 ({11, 19} : Finset ℕ)) 69 = ((16 : ℚ) / 1045) := by
      unfold w20Cross2
      rw [show (((insert 5 ({11, 19} : Finset ℕ))) ×ˢ ((insert 5 ({11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = {(11, 19), (5, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((16002 : ℚ) / 11495)) + (51 : ℚ) / (218405 : ℚ) ≤
        ∑ s ∈ ({3, 17, 23, 51, 69} : Finset ℕ), (s : ℚ) * (((16002 : ℚ) / 11495) - (w20Fprod (insert 5 ({11, 19} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({11, 19} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (C := ({5} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 5 ({11, 19} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({11, 19} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 7 then 1 else if p = 11 then 2 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 7
        omega
      · show 2 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 11 ^ D'.factorization 11 * 19 ^ D'.factorization 19 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 19 = 7 * 11 ^ D'.factorization 11 := by
          unfold w8Cofactor
          rw [hexpD 19 (haqD 19 (by decide))]
          nth_rewrite 1 [hDeq]
          nth_rewrite 1 [hDeqD']
          rw [show 7 * (11 ^ D'.factorization 11 * 19 ^ D'.factorization 19) =
              19 ^ D'.factorization 19 * (7 * 11 ^ D'.factorization 11) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 19 by norm_num))
        have hbD' : 19 ∣ D' := (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
        have hresb : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right hbD' 7)
        rw [hcof] at hresb
        have hpow : 7 * 11 ^ D'.factorization 11 ≤ 7 * 11 ^ (2 - 1) :=
          Nat.mul_le_mul_left 7 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at hpow hresb
        omega
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((160 : ℚ) / 121) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 7 then 1 else if p = 11 then 2 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 7 ({11, 19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 7 then 1 else if p = 11 then 2 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((160 : ℚ) / 121) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 16093 ≤ D := by
      have hprodle : (∏ p ∈ (insert 7 ({11, 19} : Finset ℕ)), p ^ (fun p => if p = 7 then 1 else if p = 11 then 2 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 7 ({11, 19} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 7 ({11, 19} : Finset ℕ)), p ^ (fun p => if p = 7 then 1 else if p = 11 then 2 else if p = 19 then 1 else 1) p) = 16093 := by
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
    have hmissD' : ∀ r ∈ ({3, 17, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 17, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 17, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 17, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 17, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 17, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 7)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 17, 23, 51, 69} : Finset ℕ) ⊆ (∏ r ∈ ({3, 17, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 17, 23} : Finset ℕ), r) = 1173 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 7 ({11, 19} : Finset ℕ)) (w20Kappa 3 ({7} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 7 ({11, 19} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 7 ({11, 19} : Finset ℕ))) ×ˢ ((insert 7 ({11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 7 ({11, 19} : Finset ℕ)) (w20Kappa 17 ({7} : Finset ℕ)) = ((96 : ℚ) / 77) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 7 ({11, 19} : Finset ℕ)) 17 = ((1 : ℚ) / 77) := by
      unfold w20Cross2
      rw [show (((insert 7 ({11, 19} : Finset ℕ))) ×ˢ ((insert 7 ({11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(7, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 7 ({11, 19} : Finset ℕ)) (w20Kappa 23 ({7} : Finset ℕ)) = ((1920 : ℚ) / 1463) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 7 ({11, 19} : Finset ℕ)) 23 = ((37 : ℚ) / 1463) := by
      unfold w20Cross2
      rw [show (((insert 7 ({11, 19} : Finset ℕ))) ×ˢ ((insert 7 ({11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(11, 19), (7, 11), (7, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 7 ({11, 19} : Finset ℕ)) (w20Kappa 51 ({7} : Finset ℕ)) = ((1920 : ℚ) / 1463) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 7 ({11, 19} : Finset ℕ)) 51 = ((37 : ℚ) / 1463) := by
      unfold w20Cross2
      rw [show (((insert 7 ({11, 19} : Finset ℕ))) ×ˢ ((insert 7 ({11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(11, 19), (7, 11), (7, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 7 ({11, 19} : Finset ℕ)) (w20Kappa 69 ({7} : Finset ℕ)) = ((1920 : ℚ) / 1463) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 7 ({11, 19} : Finset ℕ)) 69 = ((37 : ℚ) / 1463) := by
      unfold w20Cross2
      rw [show (((insert 7 ({11, 19} : Finset ℕ))) ×ˢ ((insert 7 ({11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = {(11, 19), (7, 11), (7, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((160 : ℚ) / 121)) + (51 : ℚ) / (16093 : ℚ) ≤
        ∑ s ∈ ({3, 17, 23, 51, 69} : Finset ℕ), (s : ℚ) * (((160 : ℚ) / 121) - (w20Fprod (insert 7 ({11, 19} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({11, 19} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (C := ({7} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 7 ({11, 19} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({11, 19} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 2 else if p = 13 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 13
        omega
      · show 2 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 11 ^ D'.factorization 11 * 19 ^ D'.factorization 19 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 19 = 13 * 11 ^ D'.factorization 11 := by
          unfold w8Cofactor
          rw [hexpD 19 (haqD 19 (by decide))]
          nth_rewrite 1 [hDeq]
          nth_rewrite 1 [hDeqD']
          rw [show 13 * (11 ^ D'.factorization 11 * 19 ^ D'.factorization 19) =
              19 ^ D'.factorization 19 * (13 * 11 ^ D'.factorization 11) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 19 by norm_num))
        have hbD' : 19 ∣ D' := (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
        have hresb : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right hbD' 13)
        rw [hcof] at hresb
        have hpow : 13 * 11 ^ D'.factorization 11 ≤ 13 * 11 ^ (2 - 1) :=
          Nat.mul_le_mul_left 13 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at hpow hresb
        omega
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((1960 : ℚ) / 1573) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 2 else if p = 13 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 13 ({11, 19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 11 then 2 else if p = 13 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((1960 : ℚ) / 1573) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 29887 ≤ D := by
      have hprodle : (∏ p ∈ (insert 13 ({11, 19} : Finset ℕ)), p ^ (fun p => if p = 11 then 2 else if p = 13 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 13 ({11, 19} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 13 ({11, 19} : Finset ℕ)), p ^ (fun p => if p = 11 then 2 else if p = 13 then 1 else if p = 19 then 1 else 1) p) = 29887 := by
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
    have hmissD' : ∀ r ∈ ({3, 17, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 17, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 17, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 17, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 17, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 17, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 13)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 17, 23, 51, 69} : Finset ℕ) ⊆ (∏ r ∈ ({3, 17, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 17, 23} : Finset ℕ), r) = 1173 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 13 ({11, 19} : Finset ℕ)) (w20Kappa 3 ({13} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 13 ({11, 19} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({11, 19} : Finset ℕ))) ×ˢ ((insert 13 ({11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 13 ({11, 19} : Finset ℕ)) (w20Kappa 17 ({13} : Finset ℕ)) = ((168 : ℚ) / 143) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 13 ({11, 19} : Finset ℕ)) 17 = ((1 : ℚ) / 143) := by
      unfold w20Cross2
      rw [show (((insert 13 ({11, 19} : Finset ℕ))) ×ˢ ((insert 13 ({11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(11, 13)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 13 ({11, 19} : Finset ℕ)) (w20Kappa 23 ({13} : Finset ℕ)) = ((3360 : ℚ) / 2717) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 13 ({11, 19} : Finset ℕ)) 23 = ((43 : ℚ) / 2717) := by
      unfold w20Cross2
      rw [show (((insert 13 ({11, 19} : Finset ℕ))) ×ˢ ((insert 13 ({11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(11, 19), (11, 13), (13, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 13 ({11, 19} : Finset ℕ)) (w20Kappa 51 ({13} : Finset ℕ)) = ((3360 : ℚ) / 2717) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 13 ({11, 19} : Finset ℕ)) 51 = ((43 : ℚ) / 2717) := by
      unfold w20Cross2
      rw [show (((insert 13 ({11, 19} : Finset ℕ))) ×ˢ ((insert 13 ({11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(11, 19), (11, 13), (13, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 13 ({11, 19} : Finset ℕ)) (w20Kappa 69 ({13} : Finset ℕ)) = ((3360 : ℚ) / 2717) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 13 ({11, 19} : Finset ℕ)) 69 = ((43 : ℚ) / 2717) := by
      unfold w20Cross2
      rw [show (((insert 13 ({11, 19} : Finset ℕ))) ×ˢ ((insert 13 ({11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = {(11, 19), (11, 13), (13, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((1960 : ℚ) / 1573)) + (51 : ℚ) / (29887 : ℚ) ≤
        ∑ s ∈ ({3, 17, 23, 51, 69} : Finset ℕ), (s : ℚ) * (((1960 : ℚ) / 1573) - (w20Fprod (insert 13 ({11, 19} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({11, 19} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (C := ({13} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 13 ({11, 19} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({11, 19} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 29
        omega
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((7200 : ℚ) / 6061) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({11, 19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 11 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((7200 : ℚ) / 6061) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 10092 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({11, 19} : Finset ℕ)), p ^ (fun p => if p = 11 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({11, 19} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({11, 19} : Finset ℕ)), p ^ (fun p => if p = 11 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) p) = 6061 := by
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
    have hmissD' : ∀ r ∈ ({3, 17, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 17, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 17, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 17, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 17, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 17, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 17, 23, 51, 69} : Finset ℕ) ⊆ (∏ r ∈ ({3, 17, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 17, 23} : Finset ℕ), r) = 1173 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({11, 19} : Finset ℕ)) (w20Kappa 3 ({29} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({11, 19} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11, 19} : Finset ℕ))) ×ˢ ((insert 29 ({11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 29 ({11, 19} : Finset ℕ)) (w20Kappa 17 ({29} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 29 ({11, 19} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11, 19} : Finset ℕ))) ×ˢ ((insert 29 ({11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 29 ({11, 19} : Finset ℕ)) (w20Kappa 23 ({29} : Finset ℕ)) = ((240 : ℚ) / 209) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 29 ({11, 19} : Finset ℕ)) 23 = ((1 : ℚ) / 209) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11, 19} : Finset ℕ))) ×ˢ ((insert 29 ({11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(11, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 29 ({11, 19} : Finset ℕ)) (w20Kappa 51 ({29} : Finset ℕ)) = ((7200 : ℚ) / 6061) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 29 ({11, 19} : Finset ℕ)) 51 = ((59 : ℚ) / 6061) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11, 19} : Finset ℕ))) ×ˢ ((insert 29 ({11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(11, 19), (11, 29), (19, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 29 ({11, 19} : Finset ℕ)) (w20Kappa 69 ({29} : Finset ℕ)) = ((7200 : ℚ) / 6061) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 29 ({11, 19} : Finset ℕ)) 69 = ((59 : ℚ) / 6061) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11, 19} : Finset ℕ))) ×ˢ ((insert 29 ({11, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = {(11, 19), (11, 29), (19, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((7200 : ℚ) / 6061)) + (51 : ℚ) / (10092 : ℚ) ≤
        ∑ s ∈ ({3, 17, 23, 51, 69} : Finset ℕ), (s : ℚ) * (((7200 : ℚ) / 6061) - (w20Fprod (insert 29 ({11, 19} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({11, 19} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (C := ({29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({11, 19} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({11, 19} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_22 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({11, 23} : Finset ℕ)) :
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
  have hsuppD0 : D.primeFactors = insert q ({11, 23} : Finset ℕ) := by rw [hsuppD, hSeq]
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
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 5 then 1 else if p = 11 then 2 else if p = 23 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 5
        omega
      · show 2 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 11 ^ D'.factorization 11 * 23 ^ D'.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 23 = 5 * 11 ^ D'.factorization 11 := by
          unfold w8Cofactor
          rw [hexpD 23 (haqD 23 (by decide))]
          nth_rewrite 1 [hDeq]
          nth_rewrite 1 [hDeqD']
          rw [show 5 * (11 ^ D'.factorization 11 * 23 ^ D'.factorization 23) =
              23 ^ D'.factorization 23 * (5 * 11 ^ D'.factorization 11) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 23 by norm_num))
        have hbD' : 23 ∣ D' := (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
        have hresb : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right hbD' 5)
        rw [hcof] at hresb
        have hpow : 5 * 11 ^ D'.factorization 11 ≤ 5 * 11 ^ (2 - 1) :=
          Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 11 ^ D'.factorization 11 * 23 ^ D'.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 11 = 5 * 23 ^ D'.factorization 23 := by
          unfold w8Cofactor
          rw [hexpD 11 (haqD 11 (by decide))]
          nth_rewrite 1 [hDeq]
          nth_rewrite 1 [hDeqD']
          rw [show 5 * (11 ^ D'.factorization 11 * 23 ^ D'.factorization 23) =
              11 ^ D'.factorization 11 * (5 * 23 ^ D'.factorization 23) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 11 by norm_num))
        have hbD' : 11 ∣ D' := (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
        have hresb : 12 * 11 ≤ w8Cofactor D 11 :=
          hres 11 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right hbD' 5)
        rw [hcof] at hresb
        have hpow : 5 * 23 ^ D'.factorization 23 ≤ 5 * 23 ^ (2 - 1) :=
          Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at hpow hresb
        omega
    have ht : ((441294 : ℚ) / 320045) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 5 then 1 else if p = 11 then 2 else if p = 23 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({11, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 5 then 1 else if p = 11 then 2 else if p = 23 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((441294 : ℚ) / 320045) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 320045 ≤ D := by
      have hprodle : (∏ p ∈ (insert 5 ({11, 23} : Finset ℕ)), p ^ (fun p => if p = 5 then 1 else if p = 11 then 2 else if p = 23 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 5 ({11, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 5 ({11, 23} : Finset ℕ)), p ^ (fun p => if p = 5 then 1 else if p = 11 then 2 else if p = 23 then 2 else 1) p) = 320045 := by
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
    have hmissD' : ∀ r ∈ ({3, 17, 19} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 17, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 17, 19} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 17, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 17, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 17, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 5)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 17, 19, 51, 57, 323} : Finset ℕ) ⊆ (∏ r ∈ ({3, 17, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 17, 19} : Finset ℕ), r) = 969 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 5 ({11, 23} : Finset ℕ)) (w20Kappa 3 ({5} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 5 ({11, 23} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({11, 23} : Finset ℕ))) ×ˢ ((insert 5 ({11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 5 ({11, 23} : Finset ℕ)) (w20Kappa 17 ({5} : Finset ℕ)) = ((72 : ℚ) / 55) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 5 ({11, 23} : Finset ℕ)) 17 = ((1 : ℚ) / 55) := by
      unfold w20Cross2
      rw [show (((insert 5 ({11, 23} : Finset ℕ))) ×ˢ ((insert 5 ({11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(5, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 5 ({11, 23} : Finset ℕ)) (w20Kappa 19 ({5} : Finset ℕ)) = ((72 : ℚ) / 55) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 5 ({11, 23} : Finset ℕ)) 19 = ((1 : ℚ) / 55) := by
      unfold w20Cross2
      rw [show (((insert 5 ({11, 23} : Finset ℕ))) ×ˢ ((insert 5 ({11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(5, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 5 ({11, 23} : Finset ℕ)) (w20Kappa 51 ({5} : Finset ℕ)) = ((1728 : ℚ) / 1265) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 5 ({11, 23} : Finset ℕ)) 51 = ((39 : ℚ) / 1265) := by
      unfold w20Cross2
      rw [show (((insert 5 ({11, 23} : Finset ℕ))) ×ˢ ((insert 5 ({11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(11, 23), (5, 11), (5, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 5 ({11, 23} : Finset ℕ)) (w20Kappa 57 ({5} : Finset ℕ)) = ((1728 : ℚ) / 1265) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 5 ({11, 23} : Finset ℕ)) 57 = ((16 : ℚ) / 1265) := by
      unfold w20Cross2
      rw [show (((insert 5 ({11, 23} : Finset ℕ))) ×ˢ ((insert 5 ({11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = {(11, 23), (5, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 5 ({11, 23} : Finset ℕ)) (w20Kappa 323 ({5} : Finset ℕ)) = ((19152 : ℚ) / 13915) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 5 ({11, 23} : Finset ℕ)) 323 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({11, 23} : Finset ℕ))) ×ˢ ((insert 5 ({11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 323 ≤ x.1 * x.2 ∧ x.1 < 323 ∧ x.2 < 323) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((441294 : ℚ) / 320045)) + (51 : ℚ) / (320045 : ℚ) ≤
        ∑ s ∈ ({3, 17, 19, 51, 57, 323} : Finset ℕ), (s : ℚ) * (((441294 : ℚ) / 320045) - (w20Fprod (insert 5 ({11, 23} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({11, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (C := ({5} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 5 ({11, 23} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({11, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 7 then 1 else if p = 11 then 2 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 7
        omega
      · show 2 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 11 ^ D'.factorization 11 * 23 ^ D'.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 23 = 7 * 11 ^ D'.factorization 11 := by
          unfold w8Cofactor
          rw [hexpD 23 (haqD 23 (by decide))]
          nth_rewrite 1 [hDeq]
          nth_rewrite 1 [hDeqD']
          rw [show 7 * (11 ^ D'.factorization 11 * 23 ^ D'.factorization 23) =
              23 ^ D'.factorization 23 * (7 * 11 ^ D'.factorization 11) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 23 by norm_num))
        have hbD' : 23 ∣ D' := (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
        have hresb : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right hbD' 7)
        rw [hcof] at hresb
        have hpow : 7 * 11 ^ D'.factorization 11 ≤ 7 * 11 ^ (2 - 1) :=
          Nat.mul_le_mul_left 7 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at hpow hresb
        omega
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((3648 : ℚ) / 2783) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 7 then 1 else if p = 11 then 2 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 7 ({11, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 7 then 1 else if p = 11 then 2 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((3648 : ℚ) / 2783) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 19481 ≤ D := by
      have hprodle : (∏ p ∈ (insert 7 ({11, 23} : Finset ℕ)), p ^ (fun p => if p = 7 then 1 else if p = 11 then 2 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 7 ({11, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 7 ({11, 23} : Finset ℕ)), p ^ (fun p => if p = 7 then 1 else if p = 11 then 2 else if p = 23 then 1 else 1) p) = 19481 := by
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
    have hmissD' : ∀ r ∈ ({3, 17, 19} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 17, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 17, 19} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 17, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 17, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 17, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 7)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 17, 19, 51, 57} : Finset ℕ) ⊆ (∏ r ∈ ({3, 17, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 17, 19} : Finset ℕ), r) = 969 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 7 ({11, 23} : Finset ℕ)) (w20Kappa 3 ({7} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 7 ({11, 23} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 7 ({11, 23} : Finset ℕ))) ×ˢ ((insert 7 ({11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 7 ({11, 23} : Finset ℕ)) (w20Kappa 17 ({7} : Finset ℕ)) = ((96 : ℚ) / 77) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 7 ({11, 23} : Finset ℕ)) 17 = ((1 : ℚ) / 77) := by
      unfold w20Cross2
      rw [show (((insert 7 ({11, 23} : Finset ℕ))) ×ˢ ((insert 7 ({11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(7, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 7 ({11, 23} : Finset ℕ)) (w20Kappa 19 ({7} : Finset ℕ)) = ((96 : ℚ) / 77) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 7 ({11, 23} : Finset ℕ)) 19 = ((1 : ℚ) / 77) := by
      unfold w20Cross2
      rw [show (((insert 7 ({11, 23} : Finset ℕ))) ×ˢ ((insert 7 ({11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(7, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 7 ({11, 23} : Finset ℕ)) (w20Kappa 51 ({7} : Finset ℕ)) = ((2304 : ℚ) / 1771) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 7 ({11, 23} : Finset ℕ)) 51 = ((41 : ℚ) / 1771) := by
      unfold w20Cross2
      rw [show (((insert 7 ({11, 23} : Finset ℕ))) ×ˢ ((insert 7 ({11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(11, 23), (7, 11), (7, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 7 ({11, 23} : Finset ℕ)) (w20Kappa 57 ({7} : Finset ℕ)) = ((2304 : ℚ) / 1771) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 7 ({11, 23} : Finset ℕ)) 57 = ((41 : ℚ) / 1771) := by
      unfold w20Cross2
      rw [show (((insert 7 ({11, 23} : Finset ℕ))) ×ˢ ((insert 7 ({11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = {(11, 23), (7, 11), (7, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((3648 : ℚ) / 2783)) + (51 : ℚ) / (19481 : ℚ) ≤
        ∑ s ∈ ({3, 17, 19, 51, 57} : Finset ℕ), (s : ℚ) * (((3648 : ℚ) / 2783) - (w20Fprod (insert 7 ({11, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({11, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (C := ({7} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 7 ({11, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({11, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 2 else if p = 13 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 13
        omega
      · show 2 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 11 ^ D'.factorization 11 * 23 ^ D'.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 23 = 13 * 11 ^ D'.factorization 11 := by
          unfold w8Cofactor
          rw [hexpD 23 (haqD 23 (by decide))]
          nth_rewrite 1 [hDeq]
          nth_rewrite 1 [hDeqD']
          rw [show 13 * (11 ^ D'.factorization 11 * 23 ^ D'.factorization 23) =
              23 ^ D'.factorization 23 * (13 * 11 ^ D'.factorization 11) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 23 by norm_num))
        have hbD' : 23 ∣ D' := (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
        have hresb : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right hbD' 13)
        rw [hcof] at hresb
        have hpow : 13 * 11 ^ D'.factorization 11 ≤ 13 * 11 ^ (2 - 1) :=
          Nat.mul_le_mul_left 13 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at hpow hresb
        omega
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((44688 : ℚ) / 36179) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 2 else if p = 13 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 13 ({11, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 11 then 2 else if p = 13 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((44688 : ℚ) / 36179) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 36179 ≤ D := by
      have hprodle : (∏ p ∈ (insert 13 ({11, 23} : Finset ℕ)), p ^ (fun p => if p = 11 then 2 else if p = 13 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 13 ({11, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 13 ({11, 23} : Finset ℕ)), p ^ (fun p => if p = 11 then 2 else if p = 13 then 1 else if p = 23 then 1 else 1) p) = 36179 := by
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
    have hmissD' : ∀ r ∈ ({3, 17, 19} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 17, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 17, 19} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 17, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 17, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 17, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 13)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 17, 19, 51, 57} : Finset ℕ) ⊆ (∏ r ∈ ({3, 17, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 17, 19} : Finset ℕ), r) = 969 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 13 ({11, 23} : Finset ℕ)) (w20Kappa 3 ({13} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 13 ({11, 23} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({11, 23} : Finset ℕ))) ×ˢ ((insert 13 ({11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 13 ({11, 23} : Finset ℕ)) (w20Kappa 17 ({13} : Finset ℕ)) = ((168 : ℚ) / 143) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 13 ({11, 23} : Finset ℕ)) 17 = ((1 : ℚ) / 143) := by
      unfold w20Cross2
      rw [show (((insert 13 ({11, 23} : Finset ℕ))) ×ˢ ((insert 13 ({11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(11, 13)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 13 ({11, 23} : Finset ℕ)) (w20Kappa 19 ({13} : Finset ℕ)) = ((168 : ℚ) / 143) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 13 ({11, 23} : Finset ℕ)) 19 = ((1 : ℚ) / 143) := by
      unfold w20Cross2
      rw [show (((insert 13 ({11, 23} : Finset ℕ))) ×ˢ ((insert 13 ({11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(11, 13)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 13 ({11, 23} : Finset ℕ)) (w20Kappa 51 ({13} : Finset ℕ)) = ((4032 : ℚ) / 3289) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 13 ({11, 23} : Finset ℕ)) 51 = ((47 : ℚ) / 3289) := by
      unfold w20Cross2
      rw [show (((insert 13 ({11, 23} : Finset ℕ))) ×ˢ ((insert 13 ({11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(11, 23), (11, 13), (13, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 13 ({11, 23} : Finset ℕ)) (w20Kappa 57 ({13} : Finset ℕ)) = ((4032 : ℚ) / 3289) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 13 ({11, 23} : Finset ℕ)) 57 = ((47 : ℚ) / 3289) := by
      unfold w20Cross2
      rw [show (((insert 13 ({11, 23} : Finset ℕ))) ×ˢ ((insert 13 ({11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = {(11, 23), (11, 13), (13, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((44688 : ℚ) / 36179)) + (51 : ℚ) / (36179 : ℚ) ≤
        ∑ s ∈ ({3, 17, 19, 51, 57} : Finset ℕ), (s : ℚ) * (((44688 : ℚ) / 36179) - (w20Fprod (insert 13 ({11, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({11, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (C := ({13} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 13 ({11, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({11, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 29
        omega
      · show 1 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((8640 : ℚ) / 7337) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({11, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 11 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((8640 : ℚ) / 7337) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 10092 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({11, 23} : Finset ℕ)), p ^ (fun p => if p = 11 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({11, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({11, 23} : Finset ℕ)), p ^ (fun p => if p = 11 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p) = 7337 := by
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
    have hmissD' : ∀ r ∈ ({3, 17, 19} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 17, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 17, 19} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 17, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 17, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 17, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 17, 19, 51, 57} : Finset ℕ) ⊆ (∏ r ∈ ({3, 17, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 17, 19} : Finset ℕ), r) = 969 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({11, 23} : Finset ℕ)) (w20Kappa 3 ({29} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({11, 23} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11, 23} : Finset ℕ))) ×ˢ ((insert 29 ({11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 29 ({11, 23} : Finset ℕ)) (w20Kappa 17 ({29} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 29 ({11, 23} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11, 23} : Finset ℕ))) ×ˢ ((insert 29 ({11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 29 ({11, 23} : Finset ℕ)) (w20Kappa 19 ({29} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 29 ({11, 23} : Finset ℕ)) 19 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11, 23} : Finset ℕ))) ×ˢ ((insert 29 ({11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 29 ({11, 23} : Finset ℕ)) (w20Kappa 51 ({29} : Finset ℕ)) = ((8640 : ℚ) / 7337) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 29 ({11, 23} : Finset ℕ)) 51 = ((63 : ℚ) / 7337) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11, 23} : Finset ℕ))) ×ˢ ((insert 29 ({11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(11, 23), (11, 29), (23, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 29 ({11, 23} : Finset ℕ)) (w20Kappa 57 ({29} : Finset ℕ)) = ((8640 : ℚ) / 7337) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 29 ({11, 23} : Finset ℕ)) 57 = ((63 : ℚ) / 7337) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11, 23} : Finset ℕ))) ×ˢ ((insert 29 ({11, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = {(11, 23), (11, 29), (23, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((8640 : ℚ) / 7337)) + (51 : ℚ) / (10092 : ℚ) ≤
        ∑ s ∈ ({3, 17, 19, 51, 57} : Finset ℕ), (s : ℚ) * (((8640 : ℚ) / 7337) - (w20Fprod (insert 29 ({11, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({11, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (C := ({29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({11, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({11, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_23 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({11} : Finset ℕ)) :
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
  have hsuppD0 : D.primeFactors = insert q ({11} : Finset ℕ) := by rw [hsuppD, hSeq]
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
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 5 then 1 else if p = 11 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 5
        omega
      · show 2 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 11 ^ D'.factorization 11 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 5 ≤ D' := by
          have h1 := hres 5 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 11 ^ D'.factorization 11 ≤ 11 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((798 : ℚ) / 605) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 5 then 1 else if p = 11 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({11} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 5 then 1 else if p = 11 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((798 : ℚ) / 605) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 15972 ≤ D := by
      have hprodle : (∏ p ∈ (insert 5 ({11} : Finset ℕ)), p ^ (fun p => if p = 5 then 1 else if p = 11 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 5 ({11} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 5 ({11} : Finset ℕ)), p ^ (fun p => if p = 5 then 1 else if p = 11 then 2 else 1) p) = 605 := by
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
    have hmissD' : ∀ r ∈ ({3, 17, 19, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 17, 19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 17, 19, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 17, 19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 17, 19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 17, 19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 5)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 17, 19, 23, 51, 57, 69} : Finset ℕ) ⊆ (∏ r ∈ ({3, 17, 19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 17, 19, 23} : Finset ℕ), r) = 22287 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 5 ({11} : Finset ℕ)) (w20Kappa 3 ({5} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 5 ({11} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({11} : Finset ℕ))) ×ˢ ((insert 5 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 5 ({11} : Finset ℕ)) (w20Kappa 17 ({5} : Finset ℕ)) = ((72 : ℚ) / 55) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 5 ({11} : Finset ℕ)) 17 = ((1 : ℚ) / 55) := by
      unfold w20Cross2
      rw [show (((insert 5 ({11} : Finset ℕ))) ×ˢ ((insert 5 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(5, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 5 ({11} : Finset ℕ)) (w20Kappa 19 ({5} : Finset ℕ)) = ((72 : ℚ) / 55) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 5 ({11} : Finset ℕ)) 19 = ((1 : ℚ) / 55) := by
      unfold w20Cross2
      rw [show (((insert 5 ({11} : Finset ℕ))) ×ˢ ((insert 5 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(5, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 5 ({11} : Finset ℕ)) (w20Kappa 23 ({5} : Finset ℕ)) = ((72 : ℚ) / 55) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 5 ({11} : Finset ℕ)) 23 = ((1 : ℚ) / 55) := by
      unfold w20Cross2
      rw [show (((insert 5 ({11} : Finset ℕ))) ×ˢ ((insert 5 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(5, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 5 ({11} : Finset ℕ)) (w20Kappa 51 ({5} : Finset ℕ)) = ((72 : ℚ) / 55) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 5 ({11} : Finset ℕ)) 51 = ((1 : ℚ) / 55) := by
      unfold w20Cross2
      rw [show (((insert 5 ({11} : Finset ℕ))) ×ˢ ((insert 5 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(5, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 5 ({11} : Finset ℕ)) (w20Kappa 57 ({5} : Finset ℕ)) = ((72 : ℚ) / 55) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 5 ({11} : Finset ℕ)) 57 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({11} : Finset ℕ))) ×ˢ ((insert 5 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 5 ({11} : Finset ℕ)) (w20Kappa 69 ({5} : Finset ℕ)) = ((72 : ℚ) / 55) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 5 ({11} : Finset ℕ)) 69 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({11} : Finset ℕ))) ×ˢ ((insert 5 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((798 : ℚ) / 605)) + (51 : ℚ) / (15972 : ℚ) ≤
        ∑ s ∈ ({3, 17, 19, 23, 51, 57, 69} : Finset ℕ), (s : ℚ) * (((798 : ℚ) / 605) - (w20Fprod (insert 5 ({11} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({11} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (C := ({5} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 5 ({11} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({11} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 7 then 1 else if p = 11 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 7
        omega
      · show 2 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 11 ^ D'.factorization 11 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 7 ≤ D' := by
          have h1 := hres 7 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 11 ^ D'.factorization 11 ≤ 11 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((152 : ℚ) / 121) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 7 then 1 else if p = 11 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 7 ({11} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 7 then 1 else if p = 11 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((152 : ℚ) / 121) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 15972 ≤ D := by
      have hprodle : (∏ p ∈ (insert 7 ({11} : Finset ℕ)), p ^ (fun p => if p = 7 then 1 else if p = 11 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 7 ({11} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 7 ({11} : Finset ℕ)), p ^ (fun p => if p = 7 then 1 else if p = 11 then 2 else 1) p) = 847 := by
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
    have hmissD' : ∀ r ∈ ({3, 17, 19, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 17, 19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 17, 19, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 17, 19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 17, 19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 17, 19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 7)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 17, 19, 23, 51, 57, 69} : Finset ℕ) ⊆ (∏ r ∈ ({3, 17, 19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 17, 19, 23} : Finset ℕ), r) = 22287 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 7 ({11} : Finset ℕ)) (w20Kappa 3 ({7} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 7 ({11} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 7 ({11} : Finset ℕ))) ×ˢ ((insert 7 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 7 ({11} : Finset ℕ)) (w20Kappa 17 ({7} : Finset ℕ)) = ((96 : ℚ) / 77) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 7 ({11} : Finset ℕ)) 17 = ((1 : ℚ) / 77) := by
      unfold w20Cross2
      rw [show (((insert 7 ({11} : Finset ℕ))) ×ˢ ((insert 7 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(7, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 7 ({11} : Finset ℕ)) (w20Kappa 19 ({7} : Finset ℕ)) = ((96 : ℚ) / 77) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 7 ({11} : Finset ℕ)) 19 = ((1 : ℚ) / 77) := by
      unfold w20Cross2
      rw [show (((insert 7 ({11} : Finset ℕ))) ×ˢ ((insert 7 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(7, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 7 ({11} : Finset ℕ)) (w20Kappa 23 ({7} : Finset ℕ)) = ((96 : ℚ) / 77) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 7 ({11} : Finset ℕ)) 23 = ((1 : ℚ) / 77) := by
      unfold w20Cross2
      rw [show (((insert 7 ({11} : Finset ℕ))) ×ˢ ((insert 7 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(7, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 7 ({11} : Finset ℕ)) (w20Kappa 51 ({7} : Finset ℕ)) = ((96 : ℚ) / 77) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 7 ({11} : Finset ℕ)) 51 = ((1 : ℚ) / 77) := by
      unfold w20Cross2
      rw [show (((insert 7 ({11} : Finset ℕ))) ×ˢ ((insert 7 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(7, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 7 ({11} : Finset ℕ)) (w20Kappa 57 ({7} : Finset ℕ)) = ((96 : ℚ) / 77) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 7 ({11} : Finset ℕ)) 57 = ((1 : ℚ) / 77) := by
      unfold w20Cross2
      rw [show (((insert 7 ({11} : Finset ℕ))) ×ˢ ((insert 7 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = {(7, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 7 ({11} : Finset ℕ)) (w20Kappa 69 ({7} : Finset ℕ)) = ((96 : ℚ) / 77) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 7 ({11} : Finset ℕ)) 69 = ((1 : ℚ) / 77) := by
      unfold w20Cross2
      rw [show (((insert 7 ({11} : Finset ℕ))) ×ˢ ((insert 7 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = {(7, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((152 : ℚ) / 121)) + (51 : ℚ) / (15972 : ℚ) ≤
        ∑ s ∈ ({3, 17, 19, 23, 51, 57, 69} : Finset ℕ), (s : ℚ) * (((152 : ℚ) / 121) - (w20Fprod (insert 7 ({11} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({11} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (C := ({7} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 7 ({11} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({11} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 3 else if p = 13 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 13
        omega
      · show 3 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 11 ^ D'.factorization 11 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 13 ≤ D' := by
          have h1 := hres 13 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 11 ^ D'.factorization 11 ≤ 11 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((20496 : ℚ) / 17303) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 3 else if p = 13 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 13 ({11} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 11 then 3 else if p = 13 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((20496 : ℚ) / 17303) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 175692 ≤ D := by
      have hprodle : (∏ p ∈ (insert 13 ({11} : Finset ℕ)), p ^ (fun p => if p = 11 then 3 else if p = 13 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 13 ({11} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 13 ({11} : Finset ℕ)), p ^ (fun p => if p = 11 then 3 else if p = 13 then 1 else 1) p) = 17303 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 175692 ≤ D := by
        have hED0 : w8Cofactor D 11 * 11 ^ D.factorization 11 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 11)
        have hres0 : 12 * 11 ≤ w8Cofactor D 11 :=
          hres 11 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 11 ^ 3 ≤ 11 ^ D.factorization 11 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 11 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 11) * 11 ^ 3 ≤ w8Cofactor D 11 * 11 ^ D.factorization 11 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 175692 = (12 * 11) * 11 ^ 3 := by norm_num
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
    have hmissD' : ∀ r ∈ ({3, 17, 19, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 17, 19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 17, 19, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 17, 19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 17, 19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 17, 19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 13)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 17, 19, 23, 51, 57, 69, 323, 391, 437, 969, 1173, 1311} : Finset ℕ) ⊆ (∏ r ∈ ({3, 17, 19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 17, 19, 23} : Finset ℕ), r) = 22287 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 13 ({11} : Finset ℕ)) (w20Kappa 3 ({13} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 13 ({11} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({11} : Finset ℕ))) ×ˢ ((insert 13 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 13 ({11} : Finset ℕ)) (w20Kappa 17 ({13} : Finset ℕ)) = ((168 : ℚ) / 143) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 13 ({11} : Finset ℕ)) 17 = ((1 : ℚ) / 143) := by
      unfold w20Cross2
      rw [show (((insert 13 ({11} : Finset ℕ))) ×ˢ ((insert 13 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(11, 13)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 13 ({11} : Finset ℕ)) (w20Kappa 19 ({13} : Finset ℕ)) = ((168 : ℚ) / 143) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 13 ({11} : Finset ℕ)) 19 = ((1 : ℚ) / 143) := by
      unfold w20Cross2
      rw [show (((insert 13 ({11} : Finset ℕ))) ×ˢ ((insert 13 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(11, 13)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 13 ({11} : Finset ℕ)) (w20Kappa 23 ({13} : Finset ℕ)) = ((168 : ℚ) / 143) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 13 ({11} : Finset ℕ)) 23 = ((1 : ℚ) / 143) := by
      unfold w20Cross2
      rw [show (((insert 13 ({11} : Finset ℕ))) ×ˢ ((insert 13 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(11, 13)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 13 ({11} : Finset ℕ)) (w20Kappa 51 ({13} : Finset ℕ)) = ((168 : ℚ) / 143) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 13 ({11} : Finset ℕ)) 51 = ((1 : ℚ) / 143) := by
      unfold w20Cross2
      rw [show (((insert 13 ({11} : Finset ℕ))) ×ˢ ((insert 13 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(11, 13)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 13 ({11} : Finset ℕ)) (w20Kappa 57 ({13} : Finset ℕ)) = ((168 : ℚ) / 143) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 13 ({11} : Finset ℕ)) 57 = ((1 : ℚ) / 143) := by
      unfold w20Cross2
      rw [show (((insert 13 ({11} : Finset ℕ))) ×ˢ ((insert 13 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = {(11, 13)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 13 ({11} : Finset ℕ)) (w20Kappa 69 ({13} : Finset ℕ)) = ((168 : ℚ) / 143) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 13 ({11} : Finset ℕ)) 69 = ((1 : ℚ) / 143) := by
      unfold w20Cross2
      rw [show (((insert 13 ({11} : Finset ℕ))) ×ˢ ((insert 13 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = {(11, 13)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 13 ({11} : Finset ℕ)) (w20Kappa 323 ({13} : Finset ℕ)) = ((1862 : ℚ) / 1573) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 13 ({11} : Finset ℕ)) 323 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({11} : Finset ℕ))) ×ˢ ((insert 13 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 323 ≤ x.1 * x.2 ∧ x.1 < 323 ∧ x.2 < 323) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 13 ({11} : Finset ℕ)) (w20Kappa 391 ({13} : Finset ℕ)) = ((1862 : ℚ) / 1573) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 13 ({11} : Finset ℕ)) 391 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({11} : Finset ℕ))) ×ˢ ((insert 13 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 391 ≤ x.1 * x.2 ∧ x.1 < 391 ∧ x.2 < 391) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF9 : w20Fprod (insert 13 ({11} : Finset ℕ)) (w20Kappa 437 ({13} : Finset ℕ)) = ((1862 : ℚ) / 1573) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX9 : w20Cross2 (insert 13 ({11} : Finset ℕ)) 437 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({11} : Finset ℕ))) ×ˢ ((insert 13 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 437 ≤ x.1 * x.2 ∧ x.1 < 437 ∧ x.2 < 437) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF10 : w20Fprod (insert 13 ({11} : Finset ℕ)) (w20Kappa 969 ({13} : Finset ℕ)) = ((1862 : ℚ) / 1573) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX10 : w20Cross2 (insert 13 ({11} : Finset ℕ)) 969 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({11} : Finset ℕ))) ×ˢ ((insert 13 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 969 ≤ x.1 * x.2 ∧ x.1 < 969 ∧ x.2 < 969) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF11 : w20Fprod (insert 13 ({11} : Finset ℕ)) (w20Kappa 1173 ({13} : Finset ℕ)) = ((1862 : ℚ) / 1573) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX11 : w20Cross2 (insert 13 ({11} : Finset ℕ)) 1173 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({11} : Finset ℕ))) ×ˢ ((insert 13 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 1173 ≤ x.1 * x.2 ∧ x.1 < 1173 ∧ x.2 < 1173) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF12 : w20Fprod (insert 13 ({11} : Finset ℕ)) (w20Kappa 1311 ({13} : Finset ℕ)) = ((1862 : ℚ) / 1573) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX12 : w20Cross2 (insert 13 ({11} : Finset ℕ)) 1311 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({11} : Finset ℕ))) ×ˢ ((insert 13 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 1311 ≤ x.1 * x.2 ∧ x.1 < 1311 ∧ x.2 < 1311) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((20496 : ℚ) / 17303)) + (51 : ℚ) / (175692 : ℚ) ≤
        ∑ s ∈ ({3, 17, 19, 23, 51, 57, 69, 323, 391, 437, 969, 1173, 1311} : Finset ℕ), (s : ℚ) * (((20496 : ℚ) / 17303) - (w20Fprod (insert 13 ({11} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({11} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8, hF9, hX9, hF10, hX10, hF11, hX11, hF12, hX12]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (C := ({13} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 13 ({11} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({11} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 3 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 29
        omega
      · show 3 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 11 ^ D'.factorization 11 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 29 ≤ D' := by
          have h1 := hres 29 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 11 ^ D'.factorization 11 ≤ 11 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((43920 : ℚ) / 38599) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 3 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({11} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 11 then 3 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((43920 : ℚ) / 38599) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 175692 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({11} : Finset ℕ)), p ^ (fun p => if p = 11 then 3 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({11} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({11} : Finset ℕ)), p ^ (fun p => if p = 11 then 3 else if p = 29 then 1 else 1) p) = 38599 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 175692 ≤ D := by
        have hED0 : w8Cofactor D 11 * 11 ^ D.factorization 11 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 11)
        have hres0 : 12 * 11 ≤ w8Cofactor D 11 :=
          hres 11 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 11 ^ 3 ≤ 11 ^ D.factorization 11 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 11 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 11) * 11 ^ 3 ≤ w8Cofactor D 11 * 11 ^ D.factorization 11 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 175692 = (12 * 11) * 11 ^ 3 := by norm_num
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
    have hmissD' : ∀ r ∈ ({3, 17, 19, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 17, 19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 17, 19, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 17, 19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 17, 19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 17, 19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 17, 19, 23, 51, 57, 69, 323, 391, 437, 969, 1173, 1311} : Finset ℕ) ⊆ (∏ r ∈ ({3, 17, 19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 17, 19, 23} : Finset ℕ), r) = 22287 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({11} : Finset ℕ)) (w20Kappa 3 ({29} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({11} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11} : Finset ℕ))) ×ˢ ((insert 29 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 29 ({11} : Finset ℕ)) (w20Kappa 17 ({29} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 29 ({11} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11} : Finset ℕ))) ×ˢ ((insert 29 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 29 ({11} : Finset ℕ)) (w20Kappa 19 ({29} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 29 ({11} : Finset ℕ)) 19 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11} : Finset ℕ))) ×ˢ ((insert 29 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 29 ({11} : Finset ℕ)) (w20Kappa 23 ({29} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 29 ({11} : Finset ℕ)) 23 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11} : Finset ℕ))) ×ˢ ((insert 29 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 29 ({11} : Finset ℕ)) (w20Kappa 51 ({29} : Finset ℕ)) = ((360 : ℚ) / 319) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 29 ({11} : Finset ℕ)) 51 = ((1 : ℚ) / 319) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11} : Finset ℕ))) ×ˢ ((insert 29 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(11, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 29 ({11} : Finset ℕ)) (w20Kappa 57 ({29} : Finset ℕ)) = ((360 : ℚ) / 319) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 29 ({11} : Finset ℕ)) 57 = ((1 : ℚ) / 319) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11} : Finset ℕ))) ×ˢ ((insert 29 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = {(11, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 29 ({11} : Finset ℕ)) (w20Kappa 69 ({29} : Finset ℕ)) = ((360 : ℚ) / 319) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 29 ({11} : Finset ℕ)) 69 = ((1 : ℚ) / 319) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11} : Finset ℕ))) ×ˢ ((insert 29 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = {(11, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 29 ({11} : Finset ℕ)) (w20Kappa 323 ({29} : Finset ℕ)) = ((3990 : ℚ) / 3509) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 29 ({11} : Finset ℕ)) 323 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11} : Finset ℕ))) ×ˢ ((insert 29 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 323 ≤ x.1 * x.2 ∧ x.1 < 323 ∧ x.2 < 323) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 29 ({11} : Finset ℕ)) (w20Kappa 391 ({29} : Finset ℕ)) = ((3990 : ℚ) / 3509) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 29 ({11} : Finset ℕ)) 391 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11} : Finset ℕ))) ×ˢ ((insert 29 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 391 ≤ x.1 * x.2 ∧ x.1 < 391 ∧ x.2 < 391) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF9 : w20Fprod (insert 29 ({11} : Finset ℕ)) (w20Kappa 437 ({29} : Finset ℕ)) = ((3990 : ℚ) / 3509) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX9 : w20Cross2 (insert 29 ({11} : Finset ℕ)) 437 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11} : Finset ℕ))) ×ˢ ((insert 29 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 437 ≤ x.1 * x.2 ∧ x.1 < 437 ∧ x.2 < 437) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF10 : w20Fprod (insert 29 ({11} : Finset ℕ)) (w20Kappa 969 ({29} : Finset ℕ)) = ((3990 : ℚ) / 3509) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX10 : w20Cross2 (insert 29 ({11} : Finset ℕ)) 969 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11} : Finset ℕ))) ×ˢ ((insert 29 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 969 ≤ x.1 * x.2 ∧ x.1 < 969 ∧ x.2 < 969) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF11 : w20Fprod (insert 29 ({11} : Finset ℕ)) (w20Kappa 1173 ({29} : Finset ℕ)) = ((3990 : ℚ) / 3509) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX11 : w20Cross2 (insert 29 ({11} : Finset ℕ)) 1173 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11} : Finset ℕ))) ×ˢ ((insert 29 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 1173 ≤ x.1 * x.2 ∧ x.1 < 1173 ∧ x.2 < 1173) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF12 : w20Fprod (insert 29 ({11} : Finset ℕ)) (w20Kappa 1311 ({29} : Finset ℕ)) = ((3990 : ℚ) / 3509) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX12 : w20Cross2 (insert 29 ({11} : Finset ℕ)) 1311 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11} : Finset ℕ))) ×ˢ ((insert 29 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 1311 ≤ x.1 * x.2 ∧ x.1 < 1311 ∧ x.2 < 1311) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((43920 : ℚ) / 38599)) + (51 : ℚ) / (175692 : ℚ) ≤
        ∑ s ∈ ({3, 17, 19, 23, 51, 57, 69, 323, 391, 437, 969, 1173, 1311} : Finset ℕ), (s : ℚ) * (((43920 : ℚ) / 38599) - (w20Fprod (insert 29 ({11} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({11} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8, hF9, hX9, hF10, hX10, hF11, hX11, hF12, hX12]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (C := ({29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({11} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({11} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_24 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({17, 19, 23} : Finset ℕ)) :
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
  have hsuppD0 : D.primeFactors = insert q ({17, 19, 23} : Finset ℕ) := by rw [hsuppD, hSeq]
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
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 5 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 5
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
    have ht : ((10368 : ℚ) / 7429) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 5 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({17, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 5 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((10368 : ℚ) / 7429) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 37145 ≤ D := by
      have hprodle : (∏ p ∈ (insert 5 ({17, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 5 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 5 ({17, 19, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 5 ({17, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 5 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 37145 := by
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
    have hmissD' : ∀ r ∈ ({3, 11} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 11} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 5)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 11, 33} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11} : Finset ℕ), r) = 33 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 5 ({17, 19, 23} : Finset ℕ)) (w20Kappa 3 ({5} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 5 ({17, 19, 23} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({17, 19, 23} : Finset ℕ))) ×ˢ ((insert 5 ({17, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 5 ({17, 19, 23} : Finset ℕ)) (w20Kappa 11 ({5} : Finset ℕ)) = ((6 : ℚ) / 5) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 5 ({17, 19, 23} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({17, 19, 23} : Finset ℕ))) ×ˢ ((insert 5 ({17, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 5 ({17, 19, 23} : Finset ℕ)) (w20Kappa 33 ({5} : Finset ℕ)) = ((10368 : ℚ) / 7429) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 5 ({17, 19, 23} : Finset ℕ)) 33 = ((1446 : ℚ) / 37145) := by
      unfold w20Cross2
      rw [show (((insert 5 ({17, 19, 23} : Finset ℕ))) ×ˢ ((insert 5 ({17, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(17, 19), (17, 23), (19, 23), (5, 17), (5, 19), (5, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((10368 : ℚ) / 7429)) + (51 : ℚ) / (37145 : ℚ) ≤
        ∑ s ∈ ({3, 11, 33} : Finset ℕ), (s : ℚ) * (((10368 : ℚ) / 7429) - (w20Fprod (insert 5 ({17, 19, 23} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({17, 19, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (C := ({5} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 5 ({17, 19, 23} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({17, 19, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 7 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 7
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
    have ht : ((69120 : ℚ) / 52003) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 7 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 7 ({17, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 7 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((69120 : ℚ) / 52003) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 52003 ≤ D := by
      have hprodle : (∏ p ∈ (insert 7 ({17, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 7 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 7 ({17, 19, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 7 ({17, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 7 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 52003 := by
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
    have hmissD' : ∀ r ∈ ({3, 11} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 11} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 7)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 11, 33} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11} : Finset ℕ), r) = 33 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 7 ({17, 19, 23} : Finset ℕ)) (w20Kappa 3 ({7} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 7 ({17, 19, 23} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 7 ({17, 19, 23} : Finset ℕ))) ×ˢ ((insert 7 ({17, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 7 ({17, 19, 23} : Finset ℕ)) (w20Kappa 11 ({7} : Finset ℕ)) = ((8 : ℚ) / 7) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 7 ({17, 19, 23} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 7 ({17, 19, 23} : Finset ℕ))) ×ˢ ((insert 7 ({17, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 7 ({17, 19, 23} : Finset ℕ)) (w20Kappa 33 ({7} : Finset ℕ)) = ((69120 : ℚ) / 52003) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 7 ({17, 19, 23} : Finset ℕ)) 33 = ((4 : ℚ) / 133) := by
      unfold w20Cross2
      rw [show (((insert 7 ({17, 19, 23} : Finset ℕ))) ×ˢ ((insert 7 ({17, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(17, 19), (17, 23), (19, 23), (7, 17), (7, 19), (7, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((69120 : ℚ) / 52003)) + (51 : ℚ) / (52003 : ℚ) ≤
        ∑ s ∈ ({3, 11, 33} : Finset ℕ), (s : ℚ) * (((69120 : ℚ) / 52003) - (w20Fprod (insert 7 ({17, 19, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({17, 19, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (C := ({7} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 7 ({17, 19, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({17, 19, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 13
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
    have ht : ((120960 : ℚ) / 96577) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 13 ({17, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((120960 : ℚ) / 96577) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 96577 ≤ D := by
      have hprodle : (∏ p ∈ (insert 13 ({17, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 13 ({17, 19, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 13 ({17, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 96577 := by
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
    have hmissD' : ∀ r ∈ ({3, 11} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 11} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 13)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 11, 33} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11} : Finset ℕ), r) = 33 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 13 ({17, 19, 23} : Finset ℕ)) (w20Kappa 3 ({13} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 13 ({17, 19, 23} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({17, 19, 23} : Finset ℕ))) ×ˢ ((insert 13 ({17, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 13 ({17, 19, 23} : Finset ℕ)) (w20Kappa 11 ({13} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 13 ({17, 19, 23} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({17, 19, 23} : Finset ℕ))) ×ˢ ((insert 13 ({17, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 13 ({17, 19, 23} : Finset ℕ)) (w20Kappa 33 ({13} : Finset ℕ)) = ((120960 : ℚ) / 96577) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 13 ({17, 19, 23} : Finset ℕ)) 33 = ((1918 : ℚ) / 96577) := by
      unfold w20Cross2
      rw [show (((insert 13 ({17, 19, 23} : Finset ℕ))) ×ˢ ((insert 13 ({17, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(17, 19), (17, 23), (19, 23), (13, 17), (13, 19), (13, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((120960 : ℚ) / 96577)) + (51 : ℚ) / (96577 : ℚ) ≤
        ∑ s ∈ ({3, 11, 33} : Finset ℕ), (s : ℚ) * (((120960 : ℚ) / 96577) - (w20Fprod (insert 13 ({17, 19, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({17, 19, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (C := ({13} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 13 ({17, 19, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({17, 19, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 29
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
    have ht : ((259200 : ℚ) / 215441) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({17, 19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((259200 : ℚ) / 215441) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 215441 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({17, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({17, 19, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({17, 19, 23} : Finset ℕ)), p ^ (fun p => if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p) = 215441 := by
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
    have hmissD' : ∀ r ∈ ({3, 11} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 11} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 11, 33} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11} : Finset ℕ), r) = 33 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({17, 19, 23} : Finset ℕ)) (w20Kappa 3 ({29} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({17, 19, 23} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17, 19, 23} : Finset ℕ))) ×ˢ ((insert 29 ({17, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 29 ({17, 19, 23} : Finset ℕ)) (w20Kappa 11 ({29} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 29 ({17, 19, 23} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17, 19, 23} : Finset ℕ))) ×ˢ ((insert 29 ({17, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 29 ({17, 19, 23} : Finset ℕ)) (w20Kappa 33 ({29} : Finset ℕ)) = ((259200 : ℚ) / 215441) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 29 ({17, 19, 23} : Finset ℕ)) 33 = ((2862 : ℚ) / 215441) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17, 19, 23} : Finset ℕ))) ×ˢ ((insert 29 ({17, 19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(17, 19), (17, 23), (17, 29), (19, 23), (19, 29), (23, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((259200 : ℚ) / 215441)) + (51 : ℚ) / (215441 : ℚ) ≤
        ∑ s ∈ ({3, 11, 33} : Finset ℕ), (s : ℚ) * (((259200 : ℚ) / 215441) - (w20Fprod (insert 29 ({17, 19, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({17, 19, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (C := ({29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({17, 19, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({17, 19, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_25 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({17, 19} : Finset ℕ)) :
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
  have hsuppD0 : D.primeFactors = insert q ({17, 19} : Finset ℕ) := by rw [hsuppD, hSeq]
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
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 5 then 1 else if p = 17 then 2 else if p = 19 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 5
        omega
      · show 2 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 17 ^ D'.factorization 17 * 19 ^ D'.factorization 19 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 19 = 5 * 17 ^ D'.factorization 17 := by
          unfold w8Cofactor
          rw [hexpD 19 (haqD 19 (by decide))]
          nth_rewrite 1 [hDeq]
          nth_rewrite 1 [hDeqD']
          rw [show 5 * (17 ^ D'.factorization 17 * 19 ^ D'.factorization 19) =
              19 ^ D'.factorization 19 * (5 * 17 ^ D'.factorization 17) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 19 by norm_num))
        have hbD' : 19 ∣ D' := (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
        have hresb : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right hbD' 5)
        rw [hcof] at hresb
        have hpow : 5 * 17 ^ D'.factorization 17 ≤ 5 * 17 ^ (2 - 1) :=
          Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 17 ^ D'.factorization 17 * 19 ^ D'.factorization 19 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 17 = 5 * 19 ^ D'.factorization 19 := by
          unfold w8Cofactor
          rw [hexpD 17 (haqD 17 (by decide))]
          nth_rewrite 1 [hDeq]
          nth_rewrite 1 [hDeqD']
          rw [show 5 * (17 ^ D'.factorization 17 * 19 ^ D'.factorization 19) =
              17 ^ D'.factorization 17 * (5 * 19 ^ D'.factorization 19) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 17 by norm_num))
        have hbD' : 17 ∣ D' := (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
        have hresb : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right hbD' 5)
        rw [hcof] at hresb
        have hpow : 5 * 19 ^ D'.factorization 19 ≤ 5 * 19 ^ (2 - 1) :=
          Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at hpow hresb
        omega
    have ht : ((701802 : ℚ) / 521645) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 5 then 1 else if p = 17 then 2 else if p = 19 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({17, 19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 5 then 1 else if p = 17 then 2 else if p = 19 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((701802 : ℚ) / 521645) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 521645 ≤ D := by
      have hprodle : (∏ p ∈ (insert 5 ({17, 19} : Finset ℕ)), p ^ (fun p => if p = 5 then 1 else if p = 17 then 2 else if p = 19 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 5 ({17, 19} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 5 ({17, 19} : Finset ℕ)), p ^ (fun p => if p = 5 then 1 else if p = 17 then 2 else if p = 19 then 2 else 1) p) = 521645 := by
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
    have hmissD' : ∀ r ∈ ({3, 11, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 11, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 11, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 11, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 5)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 11, 23, 33, 69, 253} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11, 23} : Finset ℕ), r) = 759 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 5 ({17, 19} : Finset ℕ)) (w20Kappa 3 ({5} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 5 ({17, 19} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({17, 19} : Finset ℕ))) ×ˢ ((insert 5 ({17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 5 ({17, 19} : Finset ℕ)) (w20Kappa 11 ({5} : Finset ℕ)) = ((6 : ℚ) / 5) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 5 ({17, 19} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({17, 19} : Finset ℕ))) ×ˢ ((insert 5 ({17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 5 ({17, 19} : Finset ℕ)) (w20Kappa 23 ({5} : Finset ℕ)) = ((432 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 5 ({17, 19} : Finset ℕ)) 23 = ((41 : ℚ) / 1615) := by
      unfold w20Cross2
      rw [show (((insert 5 ({17, 19} : Finset ℕ))) ×ˢ ((insert 5 ({17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(17, 19), (5, 17), (5, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 5 ({17, 19} : Finset ℕ)) (w20Kappa 33 ({5} : Finset ℕ)) = ((432 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 5 ({17, 19} : Finset ℕ)) 33 = ((41 : ℚ) / 1615) := by
      unfold w20Cross2
      rw [show (((insert 5 ({17, 19} : Finset ℕ))) ×ˢ ((insert 5 ({17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(17, 19), (5, 17), (5, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 5 ({17, 19} : Finset ℕ)) (w20Kappa 69 ({5} : Finset ℕ)) = ((432 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 5 ({17, 19} : Finset ℕ)) 69 = ((41 : ℚ) / 1615) := by
      unfold w20Cross2
      rw [show (((insert 5 ({17, 19} : Finset ℕ))) ×ˢ ((insert 5 ({17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = {(17, 19), (5, 17), (5, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 5 ({17, 19} : Finset ℕ)) (w20Kappa 253 ({5} : Finset ℕ)) = ((432 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 5 ({17, 19} : Finset ℕ)) 253 = ((1 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show (((insert 5 ({17, 19} : Finset ℕ))) ×ˢ ((insert 5 ({17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 253 ≤ x.1 * x.2 ∧ x.1 < 253 ∧ x.2 < 253) = {(17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((701802 : ℚ) / 521645)) + (51 : ℚ) / (521645 : ℚ) ≤
        ∑ s ∈ ({3, 11, 23, 33, 69, 253} : Finset ℕ), (s : ℚ) * (((701802 : ℚ) / 521645) - (w20Fprod (insert 5 ({17, 19} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({17, 19} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (C := ({5} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 5 ({17, 19} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({17, 19} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 7 then 1 else if p = 17 then 2 else if p = 19 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 7
        omega
      · show 2 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 17 ^ D'.factorization 17 * 19 ^ D'.factorization 19 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 19 = 7 * 17 ^ D'.factorization 17 := by
          unfold w8Cofactor
          rw [hexpD 19 (haqD 19 (by decide))]
          nth_rewrite 1 [hDeq]
          nth_rewrite 1 [hDeqD']
          rw [show 7 * (17 ^ D'.factorization 17 * 19 ^ D'.factorization 19) =
              19 ^ D'.factorization 19 * (7 * 17 ^ D'.factorization 17) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 19 by norm_num))
        have hbD' : 19 ∣ D' := (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
        have hresb : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right hbD' 7)
        rw [hcof] at hresb
        have hpow : 7 * 17 ^ D'.factorization 17 ≤ 7 * 17 ^ (2 - 1) :=
          Nat.mul_le_mul_left 7 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 17 ^ D'.factorization 17 * 19 ^ D'.factorization 19 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 17 = 7 * 19 ^ D'.factorization 19 := by
          unfold w8Cofactor
          rw [hexpD 17 (haqD 17 (by decide))]
          nth_rewrite 1 [hDeq]
          nth_rewrite 1 [hDeqD']
          rw [show 7 * (17 ^ D'.factorization 17 * 19 ^ D'.factorization 19) =
              17 ^ D'.factorization 17 * (7 * 19 ^ D'.factorization 19) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 17 by norm_num))
        have hbD' : 17 ∣ D' := (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
        have hresb : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right hbD' 7)
        rw [hcof] at hresb
        have hpow : 7 * 19 ^ D'.factorization 19 ≤ 7 * 19 ^ (2 - 1) :=
          Nat.mul_le_mul_left 7 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at hpow hresb
        omega
    have ht : ((935736 : ℚ) / 730303) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 7 then 1 else if p = 17 then 2 else if p = 19 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 7 ({17, 19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 7 then 1 else if p = 17 then 2 else if p = 19 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((935736 : ℚ) / 730303) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 730303 ≤ D := by
      have hprodle : (∏ p ∈ (insert 7 ({17, 19} : Finset ℕ)), p ^ (fun p => if p = 7 then 1 else if p = 17 then 2 else if p = 19 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 7 ({17, 19} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 7 ({17, 19} : Finset ℕ)), p ^ (fun p => if p = 7 then 1 else if p = 17 then 2 else if p = 19 then 2 else 1) p) = 730303 := by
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
    have hmissD' : ∀ r ∈ ({3, 11, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 11, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 11, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 11, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 7)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 11, 23, 33, 69, 253} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11, 23} : Finset ℕ), r) = 759 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 7 ({17, 19} : Finset ℕ)) (w20Kappa 3 ({7} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 7 ({17, 19} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 7 ({17, 19} : Finset ℕ))) ×ˢ ((insert 7 ({17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 7 ({17, 19} : Finset ℕ)) (w20Kappa 11 ({7} : Finset ℕ)) = ((8 : ℚ) / 7) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 7 ({17, 19} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 7 ({17, 19} : Finset ℕ))) ×ˢ ((insert 7 ({17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 7 ({17, 19} : Finset ℕ)) (w20Kappa 23 ({7} : Finset ℕ)) = ((2880 : ℚ) / 2261) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 7 ({17, 19} : Finset ℕ)) 23 = ((43 : ℚ) / 2261) := by
      unfold w20Cross2
      rw [show (((insert 7 ({17, 19} : Finset ℕ))) ×ˢ ((insert 7 ({17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(17, 19), (7, 17), (7, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 7 ({17, 19} : Finset ℕ)) (w20Kappa 33 ({7} : Finset ℕ)) = ((2880 : ℚ) / 2261) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 7 ({17, 19} : Finset ℕ)) 33 = ((43 : ℚ) / 2261) := by
      unfold w20Cross2
      rw [show (((insert 7 ({17, 19} : Finset ℕ))) ×ˢ ((insert 7 ({17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(17, 19), (7, 17), (7, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 7 ({17, 19} : Finset ℕ)) (w20Kappa 69 ({7} : Finset ℕ)) = ((2880 : ℚ) / 2261) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 7 ({17, 19} : Finset ℕ)) 69 = ((43 : ℚ) / 2261) := by
      unfold w20Cross2
      rw [show (((insert 7 ({17, 19} : Finset ℕ))) ×ˢ ((insert 7 ({17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = {(17, 19), (7, 17), (7, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 7 ({17, 19} : Finset ℕ)) (w20Kappa 253 ({7} : Finset ℕ)) = ((2880 : ℚ) / 2261) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 7 ({17, 19} : Finset ℕ)) 253 = ((1 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show (((insert 7 ({17, 19} : Finset ℕ))) ×ˢ ((insert 7 ({17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 253 ≤ x.1 * x.2 ∧ x.1 < 253 ∧ x.2 < 253) = {(17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((935736 : ℚ) / 730303)) + (51 : ℚ) / (730303 : ℚ) ≤
        ∑ s ∈ ({3, 11, 23, 33, 69, 253} : Finset ℕ), (s : ℚ) * (((935736 : ℚ) / 730303) - (w20Fprod (insert 7 ({17, 19} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({17, 19} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (C := ({7} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 7 ({17, 19} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({17, 19} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 13 then 1 else if p = 17 then 2 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 13
        omega
      · show 2 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 17 ^ D'.factorization 17 * 19 ^ D'.factorization 19 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 19 = 13 * 17 ^ D'.factorization 17 := by
          unfold w8Cofactor
          rw [hexpD 19 (haqD 19 (by decide))]
          nth_rewrite 1 [hDeq]
          nth_rewrite 1 [hDeqD']
          rw [show 13 * (17 ^ D'.factorization 17 * 19 ^ D'.factorization 19) =
              19 ^ D'.factorization 19 * (13 * 17 ^ D'.factorization 17) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 19 by norm_num))
        have hbD' : 19 ∣ D' := (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
        have hresb : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right hbD' 13)
        rw [hcof] at hresb
        have hpow : 13 * 17 ^ D'.factorization 17 ≤ 13 * 17 ^ (2 - 1) :=
          Nat.mul_le_mul_left 13 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at hpow hresb
        omega
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((85960 : ℚ) / 71383) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 13 then 1 else if p = 17 then 2 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 13 ({17, 19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 13 then 1 else if p = 17 then 2 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((85960 : ℚ) / 71383) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 71383 ≤ D := by
      have hprodle : (∏ p ∈ (insert 13 ({17, 19} : Finset ℕ)), p ^ (fun p => if p = 13 then 1 else if p = 17 then 2 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 13 ({17, 19} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 13 ({17, 19} : Finset ℕ)), p ^ (fun p => if p = 13 then 1 else if p = 17 then 2 else if p = 19 then 1 else 1) p) = 71383 := by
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
    have hmissD' : ∀ r ∈ ({3, 11, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 11, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 11, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 11, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 13)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 11, 23, 33, 69, 253} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11, 23} : Finset ℕ), r) = 759 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 13 ({17, 19} : Finset ℕ)) (w20Kappa 3 ({13} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 13 ({17, 19} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({17, 19} : Finset ℕ))) ×ˢ ((insert 13 ({17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 13 ({17, 19} : Finset ℕ)) (w20Kappa 11 ({13} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 13 ({17, 19} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({17, 19} : Finset ℕ))) ×ˢ ((insert 13 ({17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 13 ({17, 19} : Finset ℕ)) (w20Kappa 23 ({13} : Finset ℕ)) = ((5040 : ℚ) / 4199) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 13 ({17, 19} : Finset ℕ)) 23 = ((49 : ℚ) / 4199) := by
      unfold w20Cross2
      rw [show (((insert 13 ({17, 19} : Finset ℕ))) ×ˢ ((insert 13 ({17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(17, 19), (13, 17), (13, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 13 ({17, 19} : Finset ℕ)) (w20Kappa 33 ({13} : Finset ℕ)) = ((5040 : ℚ) / 4199) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 13 ({17, 19} : Finset ℕ)) 33 = ((49 : ℚ) / 4199) := by
      unfold w20Cross2
      rw [show (((insert 13 ({17, 19} : Finset ℕ))) ×ˢ ((insert 13 ({17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(17, 19), (13, 17), (13, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 13 ({17, 19} : Finset ℕ)) (w20Kappa 69 ({13} : Finset ℕ)) = ((5040 : ℚ) / 4199) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 13 ({17, 19} : Finset ℕ)) 69 = ((49 : ℚ) / 4199) := by
      unfold w20Cross2
      rw [show (((insert 13 ({17, 19} : Finset ℕ))) ×ˢ ((insert 13 ({17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = {(17, 19), (13, 17), (13, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 13 ({17, 19} : Finset ℕ)) (w20Kappa 253 ({13} : Finset ℕ)) = ((5040 : ℚ) / 4199) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 13 ({17, 19} : Finset ℕ)) 253 = ((1 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show (((insert 13 ({17, 19} : Finset ℕ))) ×ˢ ((insert 13 ({17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 253 ≤ x.1 * x.2 ∧ x.1 < 253 ∧ x.2 < 253) = {(17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((85960 : ℚ) / 71383)) + (51 : ℚ) / (71383 : ℚ) ≤
        ∑ s ∈ ({3, 11, 23, 33, 69, 253} : Finset ℕ), (s : ℚ) * (((85960 : ℚ) / 71383) - (w20Fprod (insert 13 ({17, 19} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({17, 19} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (C := ({13} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 13 ({17, 19} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({17, 19} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 17 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 29
        omega
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((10800 : ℚ) / 9367) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 17 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({17, 19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 17 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((10800 : ℚ) / 9367) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 10092 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({17, 19} : Finset ℕ)), p ^ (fun p => if p = 17 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({17, 19} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({17, 19} : Finset ℕ)), p ^ (fun p => if p = 17 then 1 else if p = 19 then 1 else if p = 29 then 1 else 1) p) = 9367 := by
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
    have hmissD' : ∀ r ∈ ({3, 11, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 11, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 11, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 11, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 11, 23, 33, 69, 253} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11, 23} : Finset ℕ), r) = 759 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({17, 19} : Finset ℕ)) (w20Kappa 3 ({29} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({17, 19} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17, 19} : Finset ℕ))) ×ˢ ((insert 29 ({17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 29 ({17, 19} : Finset ℕ)) (w20Kappa 11 ({29} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 29 ({17, 19} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17, 19} : Finset ℕ))) ×ˢ ((insert 29 ({17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 29 ({17, 19} : Finset ℕ)) (w20Kappa 23 ({29} : Finset ℕ)) = ((360 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 29 ({17, 19} : Finset ℕ)) 23 = ((1 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17, 19} : Finset ℕ))) ×ˢ ((insert 29 ({17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 29 ({17, 19} : Finset ℕ)) (w20Kappa 33 ({29} : Finset ℕ)) = ((10800 : ℚ) / 9367) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 29 ({17, 19} : Finset ℕ)) 33 = ((65 : ℚ) / 9367) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17, 19} : Finset ℕ))) ×ˢ ((insert 29 ({17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(17, 19), (17, 29), (19, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 29 ({17, 19} : Finset ℕ)) (w20Kappa 69 ({29} : Finset ℕ)) = ((10800 : ℚ) / 9367) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 29 ({17, 19} : Finset ℕ)) 69 = ((65 : ℚ) / 9367) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17, 19} : Finset ℕ))) ×ˢ ((insert 29 ({17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = {(17, 19), (17, 29), (19, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 29 ({17, 19} : Finset ℕ)) (w20Kappa 253 ({29} : Finset ℕ)) = ((10800 : ℚ) / 9367) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 29 ({17, 19} : Finset ℕ)) 253 = ((65 : ℚ) / 9367) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17, 19} : Finset ℕ))) ×ˢ ((insert 29 ({17, 19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 253 ≤ x.1 * x.2 ∧ x.1 < 253 ∧ x.2 < 253) = {(17, 19), (17, 29), (19, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((10800 : ℚ) / 9367)) + (51 : ℚ) / (10092 : ℚ) ≤
        ∑ s ∈ ({3, 11, 23, 33, 69, 253} : Finset ℕ), (s : ℚ) * (((10800 : ℚ) / 9367) - (w20Fprod (insert 29 ({17, 19} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({17, 19} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (C := ({29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({17, 19} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({17, 19} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_26 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({17, 23} : Finset ℕ)) :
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
  have hsuppD0 : D.primeFactors = insert q ({17, 23} : Finset ℕ) := by rw [hsuppD, hSeq]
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
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 5 then 1 else if p = 17 then 2 else if p = 23 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 5
        omega
      · show 2 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 17 ^ D'.factorization 17 * 23 ^ D'.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 23 = 5 * 17 ^ D'.factorization 17 := by
          unfold w8Cofactor
          rw [hexpD 23 (haqD 23 (by decide))]
          nth_rewrite 1 [hDeq]
          nth_rewrite 1 [hDeqD']
          rw [show 5 * (17 ^ D'.factorization 17 * 23 ^ D'.factorization 23) =
              23 ^ D'.factorization 23 * (5 * 17 ^ D'.factorization 17) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 23 by norm_num))
        have hbD' : 23 ∣ D' := (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
        have hresb : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right hbD' 5)
        rw [hcof] at hresb
        have hpow : 5 * 17 ^ D'.factorization 17 ≤ 5 * 17 ^ (2 - 1) :=
          Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 17 ^ D'.factorization 17 * 23 ^ D'.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 17 = 5 * 23 ^ D'.factorization 23 := by
          unfold w8Cofactor
          rw [hexpD 17 (haqD 17 (by decide))]
          nth_rewrite 1 [hDeq]
          nth_rewrite 1 [hDeqD']
          rw [show 5 * (17 ^ D'.factorization 17 * 23 ^ D'.factorization 23) =
              17 ^ D'.factorization 17 * (5 * 23 ^ D'.factorization 23) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 17 by norm_num))
        have hbD' : 17 ∣ D' := (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
        have hresb : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right hbD' 5)
        rw [hcof] at hresb
        have hpow : 5 * 23 ^ D'.factorization 23 ≤ 5 * 23 ^ (2 - 1) :=
          Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at hpow hresb
        omega
    have ht : ((1018626 : ℚ) / 764405) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 5 then 1 else if p = 17 then 2 else if p = 23 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({17, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 5 then 1 else if p = 17 then 2 else if p = 23 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((1018626 : ℚ) / 764405) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 764405 ≤ D := by
      have hprodle : (∏ p ∈ (insert 5 ({17, 23} : Finset ℕ)), p ^ (fun p => if p = 5 then 1 else if p = 17 then 2 else if p = 23 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 5 ({17, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 5 ({17, 23} : Finset ℕ)), p ^ (fun p => if p = 5 then 1 else if p = 17 then 2 else if p = 23 then 2 else 1) p) = 764405 := by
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
    have hmissD' : ∀ r ∈ ({3, 11, 19} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 11, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 11, 19} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 11, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 5)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 11, 19, 33, 57, 209} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11, 19} : Finset ℕ), r) = 627 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 5 ({17, 23} : Finset ℕ)) (w20Kappa 3 ({5} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 5 ({17, 23} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({17, 23} : Finset ℕ))) ×ˢ ((insert 5 ({17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 5 ({17, 23} : Finset ℕ)) (w20Kappa 11 ({5} : Finset ℕ)) = ((6 : ℚ) / 5) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 5 ({17, 23} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({17, 23} : Finset ℕ))) ×ˢ ((insert 5 ({17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 5 ({17, 23} : Finset ℕ)) (w20Kappa 19 ({5} : Finset ℕ)) = ((108 : ℚ) / 85) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 5 ({17, 23} : Finset ℕ)) 19 = ((1 : ℚ) / 85) := by
      unfold w20Cross2
      rw [show (((insert 5 ({17, 23} : Finset ℕ))) ×ˢ ((insert 5 ({17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(5, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 5 ({17, 23} : Finset ℕ)) (w20Kappa 33 ({5} : Finset ℕ)) = ((2592 : ℚ) / 1955) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 5 ({17, 23} : Finset ℕ)) 33 = ((9 : ℚ) / 391) := by
      unfold w20Cross2
      rw [show (((insert 5 ({17, 23} : Finset ℕ))) ×ˢ ((insert 5 ({17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(17, 23), (5, 17), (5, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 5 ({17, 23} : Finset ℕ)) (w20Kappa 57 ({5} : Finset ℕ)) = ((2592 : ℚ) / 1955) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 5 ({17, 23} : Finset ℕ)) 57 = ((9 : ℚ) / 391) := by
      unfold w20Cross2
      rw [show (((insert 5 ({17, 23} : Finset ℕ))) ×ˢ ((insert 5 ({17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = {(17, 23), (5, 17), (5, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 5 ({17, 23} : Finset ℕ)) (w20Kappa 209 ({5} : Finset ℕ)) = ((2592 : ℚ) / 1955) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 5 ({17, 23} : Finset ℕ)) 209 = ((1 : ℚ) / 391) := by
      unfold w20Cross2
      rw [show (((insert 5 ({17, 23} : Finset ℕ))) ×ˢ ((insert 5 ({17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 209 ≤ x.1 * x.2 ∧ x.1 < 209 ∧ x.2 < 209) = {(17, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((1018626 : ℚ) / 764405)) + (51 : ℚ) / (764405 : ℚ) ≤
        ∑ s ∈ ({3, 11, 19, 33, 57, 209} : Finset ℕ), (s : ℚ) * (((1018626 : ℚ) / 764405) - (w20Fprod (insert 5 ({17, 23} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({17, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (C := ({5} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 5 ({17, 23} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({17, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 7 then 1 else if p = 17 then 2 else if p = 23 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 7
        omega
      · show 2 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 17 ^ D'.factorization 17 * 23 ^ D'.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 23 = 7 * 17 ^ D'.factorization 17 := by
          unfold w8Cofactor
          rw [hexpD 23 (haqD 23 (by decide))]
          nth_rewrite 1 [hDeq]
          nth_rewrite 1 [hDeqD']
          rw [show 7 * (17 ^ D'.factorization 17 * 23 ^ D'.factorization 23) =
              23 ^ D'.factorization 23 * (7 * 17 ^ D'.factorization 17) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 23 by norm_num))
        have hbD' : 23 ∣ D' := (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
        have hresb : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right hbD' 7)
        rw [hcof] at hresb
        have hpow : 7 * 17 ^ D'.factorization 17 ≤ 7 * 17 ^ (2 - 1) :=
          Nat.mul_le_mul_left 7 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 17 ^ D'.factorization 17 * 23 ^ D'.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 17 = 7 * 23 ^ D'.factorization 23 := by
          unfold w8Cofactor
          rw [hexpD 17 (haqD 17 (by decide))]
          nth_rewrite 1 [hDeq]
          nth_rewrite 1 [hDeqD']
          rw [show 7 * (17 ^ D'.factorization 17 * 23 ^ D'.factorization 23) =
              17 ^ D'.factorization 17 * (7 * 23 ^ D'.factorization 23) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 17 by norm_num))
        have hbD' : 17 ∣ D' := (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
        have hresb : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right hbD' 7)
        rw [hcof] at hresb
        have hpow : 7 * 23 ^ D'.factorization 23 ≤ 7 * 23 ^ (2 - 1) :=
          Nat.mul_le_mul_left 7 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at hpow hresb
        omega
    have ht : ((194024 : ℚ) / 152881) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 7 then 1 else if p = 17 then 2 else if p = 23 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 7 ({17, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 7 then 1 else if p = 17 then 2 else if p = 23 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((194024 : ℚ) / 152881) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 1070167 ≤ D := by
      have hprodle : (∏ p ∈ (insert 7 ({17, 23} : Finset ℕ)), p ^ (fun p => if p = 7 then 1 else if p = 17 then 2 else if p = 23 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 7 ({17, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 7 ({17, 23} : Finset ℕ)), p ^ (fun p => if p = 7 then 1 else if p = 17 then 2 else if p = 23 then 2 else 1) p) = 1070167 := by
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
    have hmissD' : ∀ r ∈ ({3, 11, 19} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 11, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 11, 19} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 11, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 7)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 11, 19, 33, 57, 209} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11, 19} : Finset ℕ), r) = 627 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 7 ({17, 23} : Finset ℕ)) (w20Kappa 3 ({7} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 7 ({17, 23} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 7 ({17, 23} : Finset ℕ))) ×ˢ ((insert 7 ({17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 7 ({17, 23} : Finset ℕ)) (w20Kappa 11 ({7} : Finset ℕ)) = ((8 : ℚ) / 7) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 7 ({17, 23} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 7 ({17, 23} : Finset ℕ))) ×ˢ ((insert 7 ({17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 7 ({17, 23} : Finset ℕ)) (w20Kappa 19 ({7} : Finset ℕ)) = ((144 : ℚ) / 119) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 7 ({17, 23} : Finset ℕ)) 19 = ((1 : ℚ) / 119) := by
      unfold w20Cross2
      rw [show (((insert 7 ({17, 23} : Finset ℕ))) ×ˢ ((insert 7 ({17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(7, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 7 ({17, 23} : Finset ℕ)) (w20Kappa 33 ({7} : Finset ℕ)) = ((3456 : ℚ) / 2737) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 7 ({17, 23} : Finset ℕ)) 33 = ((47 : ℚ) / 2737) := by
      unfold w20Cross2
      rw [show (((insert 7 ({17, 23} : Finset ℕ))) ×ˢ ((insert 7 ({17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(17, 23), (7, 17), (7, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 7 ({17, 23} : Finset ℕ)) (w20Kappa 57 ({7} : Finset ℕ)) = ((3456 : ℚ) / 2737) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 7 ({17, 23} : Finset ℕ)) 57 = ((47 : ℚ) / 2737) := by
      unfold w20Cross2
      rw [show (((insert 7 ({17, 23} : Finset ℕ))) ×ˢ ((insert 7 ({17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = {(17, 23), (7, 17), (7, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 7 ({17, 23} : Finset ℕ)) (w20Kappa 209 ({7} : Finset ℕ)) = ((3456 : ℚ) / 2737) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 7 ({17, 23} : Finset ℕ)) 209 = ((1 : ℚ) / 391) := by
      unfold w20Cross2
      rw [show (((insert 7 ({17, 23} : Finset ℕ))) ×ˢ ((insert 7 ({17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 209 ≤ x.1 * x.2 ∧ x.1 < 209 ∧ x.2 < 209) = {(17, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((194024 : ℚ) / 152881)) + (51 : ℚ) / (1070167 : ℚ) ≤
        ∑ s ∈ ({3, 11, 19, 33, 57, 209} : Finset ℕ), (s : ℚ) * (((194024 : ℚ) / 152881) - (w20Fprod (insert 7 ({17, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({17, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (C := ({7} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 7 ({17, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({17, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 13 then 1 else if p = 17 then 2 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 13
        omega
      · show 2 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 17 ^ D'.factorization 17 * 23 ^ D'.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 23 = 13 * 17 ^ D'.factorization 17 := by
          unfold w8Cofactor
          rw [hexpD 23 (haqD 23 (by decide))]
          nth_rewrite 1 [hDeq]
          nth_rewrite 1 [hDeqD']
          rw [show 13 * (17 ^ D'.factorization 17 * 23 ^ D'.factorization 23) =
              23 ^ D'.factorization 23 * (13 * 17 ^ D'.factorization 17) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 23 by norm_num))
        have hbD' : 23 ∣ D' := (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
        have hresb : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right hbD' 13)
        rw [hcof] at hresb
        have hpow : 13 * 17 ^ D'.factorization 17 ≤ 13 * 17 ^ (2 - 1) :=
          Nat.mul_le_mul_left 13 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at hpow hresb
        omega
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((103152 : ℚ) / 86411) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 13 then 1 else if p = 17 then 2 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 13 ({17, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 13 then 1 else if p = 17 then 2 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((103152 : ℚ) / 86411) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 86411 ≤ D := by
      have hprodle : (∏ p ∈ (insert 13 ({17, 23} : Finset ℕ)), p ^ (fun p => if p = 13 then 1 else if p = 17 then 2 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 13 ({17, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 13 ({17, 23} : Finset ℕ)), p ^ (fun p => if p = 13 then 1 else if p = 17 then 2 else if p = 23 then 1 else 1) p) = 86411 := by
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
    have hmissD' : ∀ r ∈ ({3, 11, 19} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 11, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 11, 19} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 11, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 13)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 11, 19, 33, 57, 209} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11, 19} : Finset ℕ), r) = 627 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 13 ({17, 23} : Finset ℕ)) (w20Kappa 3 ({13} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 13 ({17, 23} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({17, 23} : Finset ℕ))) ×ˢ ((insert 13 ({17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 13 ({17, 23} : Finset ℕ)) (w20Kappa 11 ({13} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 13 ({17, 23} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({17, 23} : Finset ℕ))) ×ˢ ((insert 13 ({17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 13 ({17, 23} : Finset ℕ)) (w20Kappa 19 ({13} : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 13 ({17, 23} : Finset ℕ)) 19 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show (((insert 13 ({17, 23} : Finset ℕ))) ×ˢ ((insert 13 ({17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 13 ({17, 23} : Finset ℕ)) (w20Kappa 33 ({13} : Finset ℕ)) = ((6048 : ℚ) / 5083) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 13 ({17, 23} : Finset ℕ)) 33 = ((53 : ℚ) / 5083) := by
      unfold w20Cross2
      rw [show (((insert 13 ({17, 23} : Finset ℕ))) ×ˢ ((insert 13 ({17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(17, 23), (13, 17), (13, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 13 ({17, 23} : Finset ℕ)) (w20Kappa 57 ({13} : Finset ℕ)) = ((6048 : ℚ) / 5083) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 13 ({17, 23} : Finset ℕ)) 57 = ((53 : ℚ) / 5083) := by
      unfold w20Cross2
      rw [show (((insert 13 ({17, 23} : Finset ℕ))) ×ˢ ((insert 13 ({17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = {(17, 23), (13, 17), (13, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 13 ({17, 23} : Finset ℕ)) (w20Kappa 209 ({13} : Finset ℕ)) = ((6048 : ℚ) / 5083) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 13 ({17, 23} : Finset ℕ)) 209 = ((53 : ℚ) / 5083) := by
      unfold w20Cross2
      rw [show (((insert 13 ({17, 23} : Finset ℕ))) ×ˢ ((insert 13 ({17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 209 ≤ x.1 * x.2 ∧ x.1 < 209 ∧ x.2 < 209) = {(17, 23), (13, 17), (13, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((103152 : ℚ) / 86411)) + (51 : ℚ) / (86411 : ℚ) ≤
        ∑ s ∈ ({3, 11, 19, 33, 57, 209} : Finset ℕ), (s : ℚ) * (((103152 : ℚ) / 86411) - (w20Fprod (insert 13 ({17, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({17, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (C := ({13} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 13 ({17, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({17, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 17 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 29
        omega
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((12960 : ℚ) / 11339) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 17 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({17, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 17 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((12960 : ℚ) / 11339) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 11339 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({17, 23} : Finset ℕ)), p ^ (fun p => if p = 17 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({17, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({17, 23} : Finset ℕ)), p ^ (fun p => if p = 17 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p) = 11339 := by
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
    have hmissD' : ∀ r ∈ ({3, 11, 19} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 11, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 11, 19} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 11, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 11, 19, 33, 57, 209} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11, 19} : Finset ℕ), r) = 627 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({17, 23} : Finset ℕ)) (w20Kappa 3 ({29} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({17, 23} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17, 23} : Finset ℕ))) ×ˢ ((insert 29 ({17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 29 ({17, 23} : Finset ℕ)) (w20Kappa 11 ({29} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 29 ({17, 23} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17, 23} : Finset ℕ))) ×ˢ ((insert 29 ({17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 29 ({17, 23} : Finset ℕ)) (w20Kappa 19 ({29} : Finset ℕ)) = ((18 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 29 ({17, 23} : Finset ℕ)) 19 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17, 23} : Finset ℕ))) ×ˢ ((insert 29 ({17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 29 ({17, 23} : Finset ℕ)) (w20Kappa 33 ({29} : Finset ℕ)) = ((12960 : ℚ) / 11339) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 29 ({17, 23} : Finset ℕ)) 33 = ((3 : ℚ) / 493) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17, 23} : Finset ℕ))) ×ˢ ((insert 29 ({17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(17, 23), (17, 29), (23, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 29 ({17, 23} : Finset ℕ)) (w20Kappa 57 ({29} : Finset ℕ)) = ((12960 : ℚ) / 11339) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 29 ({17, 23} : Finset ℕ)) 57 = ((3 : ℚ) / 493) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17, 23} : Finset ℕ))) ×ˢ ((insert 29 ({17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = {(17, 23), (17, 29), (23, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 29 ({17, 23} : Finset ℕ)) (w20Kappa 209 ({29} : Finset ℕ)) = ((12960 : ℚ) / 11339) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 29 ({17, 23} : Finset ℕ)) 209 = ((3 : ℚ) / 493) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17, 23} : Finset ℕ))) ×ˢ ((insert 29 ({17, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 209 ≤ x.1 * x.2 ∧ x.1 < 209 ∧ x.2 < 209) = {(17, 23), (17, 29), (23, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((12960 : ℚ) / 11339)) + (51 : ℚ) / (11339 : ℚ) ≤
        ∑ s ∈ ({3, 11, 19, 33, 57, 209} : Finset ℕ), (s : ℚ) * (((12960 : ℚ) / 11339) - (w20Fprod (insert 29 ({17, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({17, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (C := ({29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({17, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({17, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_27 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({17} : Finset ℕ)) :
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
  have hsuppD0 : D.primeFactors = insert q ({17} : Finset ℕ) := by rw [hsuppD, hSeq]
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
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 5 then 1 else if p = 17 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 5
        omega
      · show 2 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 17 ^ D'.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 5 ≤ D' := by
          have h1 := hres 5 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 17 ^ D'.factorization 17 ≤ 17 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((1842 : ℚ) / 1445) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 5 then 1 else if p = 17 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 5 then 1 else if p = 17 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((1842 : ℚ) / 1445) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 58956 ≤ D := by
      have hprodle : (∏ p ∈ (insert 5 ({17} : Finset ℕ)), p ^ (fun p => if p = 5 then 1 else if p = 17 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 5 ({17} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 5 ({17} : Finset ℕ)), p ^ (fun p => if p = 5 then 1 else if p = 17 then 2 else 1) p) = 1445 := by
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
    have hmissD' : ∀ r ∈ ({3, 11, 19, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 11, 19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 11, 19, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 11, 19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11, 19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11, 19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 5)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 11, 19, 23, 33, 57, 69, 209, 253} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11, 19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11, 19, 23} : Finset ℕ), r) = 14421 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 5 ({17} : Finset ℕ)) (w20Kappa 3 ({5} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 5 ({17} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({17} : Finset ℕ))) ×ˢ ((insert 5 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 5 ({17} : Finset ℕ)) (w20Kappa 11 ({5} : Finset ℕ)) = ((6 : ℚ) / 5) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 5 ({17} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({17} : Finset ℕ))) ×ˢ ((insert 5 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 5 ({17} : Finset ℕ)) (w20Kappa 19 ({5} : Finset ℕ)) = ((108 : ℚ) / 85) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 5 ({17} : Finset ℕ)) 19 = ((1 : ℚ) / 85) := by
      unfold w20Cross2
      rw [show (((insert 5 ({17} : Finset ℕ))) ×ˢ ((insert 5 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(5, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 5 ({17} : Finset ℕ)) (w20Kappa 23 ({5} : Finset ℕ)) = ((108 : ℚ) / 85) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 5 ({17} : Finset ℕ)) 23 = ((1 : ℚ) / 85) := by
      unfold w20Cross2
      rw [show (((insert 5 ({17} : Finset ℕ))) ×ˢ ((insert 5 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(5, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 5 ({17} : Finset ℕ)) (w20Kappa 33 ({5} : Finset ℕ)) = ((108 : ℚ) / 85) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 5 ({17} : Finset ℕ)) 33 = ((1 : ℚ) / 85) := by
      unfold w20Cross2
      rw [show (((insert 5 ({17} : Finset ℕ))) ×ˢ ((insert 5 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(5, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 5 ({17} : Finset ℕ)) (w20Kappa 57 ({5} : Finset ℕ)) = ((108 : ℚ) / 85) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 5 ({17} : Finset ℕ)) 57 = ((1 : ℚ) / 85) := by
      unfold w20Cross2
      rw [show (((insert 5 ({17} : Finset ℕ))) ×ˢ ((insert 5 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = {(5, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 5 ({17} : Finset ℕ)) (w20Kappa 69 ({5} : Finset ℕ)) = ((108 : ℚ) / 85) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 5 ({17} : Finset ℕ)) 69 = ((1 : ℚ) / 85) := by
      unfold w20Cross2
      rw [show (((insert 5 ({17} : Finset ℕ))) ×ˢ ((insert 5 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = {(5, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 5 ({17} : Finset ℕ)) (w20Kappa 209 ({5} : Finset ℕ)) = ((108 : ℚ) / 85) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 5 ({17} : Finset ℕ)) 209 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({17} : Finset ℕ))) ×ˢ ((insert 5 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 209 ≤ x.1 * x.2 ∧ x.1 < 209 ∧ x.2 < 209) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 5 ({17} : Finset ℕ)) (w20Kappa 253 ({5} : Finset ℕ)) = ((108 : ℚ) / 85) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 5 ({17} : Finset ℕ)) 253 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({17} : Finset ℕ))) ×ˢ ((insert 5 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 253 ≤ x.1 * x.2 ∧ x.1 < 253 ∧ x.2 < 253) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((1842 : ℚ) / 1445)) + (51 : ℚ) / (58956 : ℚ) ≤
        ∑ s ∈ ({3, 11, 19, 23, 33, 57, 69, 209, 253} : Finset ℕ), (s : ℚ) * (((1842 : ℚ) / 1445) - (w20Fprod (insert 5 ({17} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({17} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (C := ({5} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 5 ({17} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({17} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 7 then 1 else if p = 17 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 7
        omega
      · show 2 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 17 ^ D'.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 7 ≤ D' := by
          have h1 := hres 7 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 17 ^ D'.factorization 17 ≤ 17 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((2456 : ℚ) / 2023) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 7 then 1 else if p = 17 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 7 ({17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 7 then 1 else if p = 17 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((2456 : ℚ) / 2023) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 58956 ≤ D := by
      have hprodle : (∏ p ∈ (insert 7 ({17} : Finset ℕ)), p ^ (fun p => if p = 7 then 1 else if p = 17 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 7 ({17} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 7 ({17} : Finset ℕ)), p ^ (fun p => if p = 7 then 1 else if p = 17 then 2 else 1) p) = 2023 := by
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
    have hmissD' : ∀ r ∈ ({3, 11, 19, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 11, 19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 11, 19, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 11, 19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11, 19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11, 19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 7)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 11, 19, 23, 33, 57, 69, 209, 253} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11, 19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11, 19, 23} : Finset ℕ), r) = 14421 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 7 ({17} : Finset ℕ)) (w20Kappa 3 ({7} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 7 ({17} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 7 ({17} : Finset ℕ))) ×ˢ ((insert 7 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 7 ({17} : Finset ℕ)) (w20Kappa 11 ({7} : Finset ℕ)) = ((8 : ℚ) / 7) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 7 ({17} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 7 ({17} : Finset ℕ))) ×ˢ ((insert 7 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 7 ({17} : Finset ℕ)) (w20Kappa 19 ({7} : Finset ℕ)) = ((144 : ℚ) / 119) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 7 ({17} : Finset ℕ)) 19 = ((1 : ℚ) / 119) := by
      unfold w20Cross2
      rw [show (((insert 7 ({17} : Finset ℕ))) ×ˢ ((insert 7 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(7, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 7 ({17} : Finset ℕ)) (w20Kappa 23 ({7} : Finset ℕ)) = ((144 : ℚ) / 119) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 7 ({17} : Finset ℕ)) 23 = ((1 : ℚ) / 119) := by
      unfold w20Cross2
      rw [show (((insert 7 ({17} : Finset ℕ))) ×ˢ ((insert 7 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(7, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 7 ({17} : Finset ℕ)) (w20Kappa 33 ({7} : Finset ℕ)) = ((144 : ℚ) / 119) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 7 ({17} : Finset ℕ)) 33 = ((1 : ℚ) / 119) := by
      unfold w20Cross2
      rw [show (((insert 7 ({17} : Finset ℕ))) ×ˢ ((insert 7 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(7, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 7 ({17} : Finset ℕ)) (w20Kappa 57 ({7} : Finset ℕ)) = ((144 : ℚ) / 119) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 7 ({17} : Finset ℕ)) 57 = ((1 : ℚ) / 119) := by
      unfold w20Cross2
      rw [show (((insert 7 ({17} : Finset ℕ))) ×ˢ ((insert 7 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = {(7, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 7 ({17} : Finset ℕ)) (w20Kappa 69 ({7} : Finset ℕ)) = ((144 : ℚ) / 119) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 7 ({17} : Finset ℕ)) 69 = ((1 : ℚ) / 119) := by
      unfold w20Cross2
      rw [show (((insert 7 ({17} : Finset ℕ))) ×ˢ ((insert 7 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = {(7, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 7 ({17} : Finset ℕ)) (w20Kappa 209 ({7} : Finset ℕ)) = ((144 : ℚ) / 119) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 7 ({17} : Finset ℕ)) 209 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 7 ({17} : Finset ℕ))) ×ˢ ((insert 7 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 209 ≤ x.1 * x.2 ∧ x.1 < 209 ∧ x.2 < 209) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 7 ({17} : Finset ℕ)) (w20Kappa 253 ({7} : Finset ℕ)) = ((144 : ℚ) / 119) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 7 ({17} : Finset ℕ)) 253 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 7 ({17} : Finset ℕ))) ×ˢ ((insert 7 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 253 ≤ x.1 * x.2 ∧ x.1 < 253 ∧ x.2 < 253) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((2456 : ℚ) / 2023)) + (51 : ℚ) / (58956 : ℚ) ≤
        ∑ s ∈ ({3, 11, 19, 23, 33, 57, 69, 209, 253} : Finset ℕ), (s : ℚ) * (((2456 : ℚ) / 2023) - (w20Fprod (insert 7 ({17} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({17} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (C := ({7} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 7 ({17} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({17} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 13 then 1 else if p = 17 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 13
        omega
      · show 2 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 17 ^ D'.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 13 ≤ D' := by
          have h1 := hres 13 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 17 ^ D'.factorization 17 ≤ 17 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((4298 : ℚ) / 3757) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 13 then 1 else if p = 17 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 13 ({17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 13 then 1 else if p = 17 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((4298 : ℚ) / 3757) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 58956 ≤ D := by
      have hprodle : (∏ p ∈ (insert 13 ({17} : Finset ℕ)), p ^ (fun p => if p = 13 then 1 else if p = 17 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 13 ({17} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 13 ({17} : Finset ℕ)), p ^ (fun p => if p = 13 then 1 else if p = 17 then 2 else 1) p) = 3757 := by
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
    have hmissD' : ∀ r ∈ ({3, 11, 19, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 11, 19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 11, 19, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 11, 19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11, 19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11, 19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 13)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 11, 19, 23, 33, 57, 69, 209, 253} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11, 19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11, 19, 23} : Finset ℕ), r) = 14421 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 13 ({17} : Finset ℕ)) (w20Kappa 3 ({13} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 13 ({17} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({17} : Finset ℕ))) ×ˢ ((insert 13 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 13 ({17} : Finset ℕ)) (w20Kappa 11 ({13} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 13 ({17} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({17} : Finset ℕ))) ×ˢ ((insert 13 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 13 ({17} : Finset ℕ)) (w20Kappa 19 ({13} : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 13 ({17} : Finset ℕ)) 19 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show (((insert 13 ({17} : Finset ℕ))) ×ˢ ((insert 13 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 13 ({17} : Finset ℕ)) (w20Kappa 23 ({13} : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 13 ({17} : Finset ℕ)) 23 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show (((insert 13 ({17} : Finset ℕ))) ×ˢ ((insert 13 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 13 ({17} : Finset ℕ)) (w20Kappa 33 ({13} : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 13 ({17} : Finset ℕ)) 33 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show (((insert 13 ({17} : Finset ℕ))) ×ˢ ((insert 13 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 13 ({17} : Finset ℕ)) (w20Kappa 57 ({13} : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 13 ({17} : Finset ℕ)) 57 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show (((insert 13 ({17} : Finset ℕ))) ×ˢ ((insert 13 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 13 ({17} : Finset ℕ)) (w20Kappa 69 ({13} : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 13 ({17} : Finset ℕ)) 69 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show (((insert 13 ({17} : Finset ℕ))) ×ˢ ((insert 13 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 13 ({17} : Finset ℕ)) (w20Kappa 209 ({13} : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 13 ({17} : Finset ℕ)) 209 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show (((insert 13 ({17} : Finset ℕ))) ×ˢ ((insert 13 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 209 ≤ x.1 * x.2 ∧ x.1 < 209 ∧ x.2 < 209) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 13 ({17} : Finset ℕ)) (w20Kappa 253 ({13} : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 13 ({17} : Finset ℕ)) 253 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({17} : Finset ℕ))) ×ˢ ((insert 13 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 253 ≤ x.1 * x.2 ∧ x.1 < 253 ∧ x.2 < 253) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((4298 : ℚ) / 3757)) + (51 : ℚ) / (58956 : ℚ) ≤
        ∑ s ∈ ({3, 11, 19, 23, 33, 57, 69, 209, 253} : Finset ℕ), (s : ℚ) * (((4298 : ℚ) / 3757) - (w20Fprod (insert 13 ({17} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({17} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (C := ({13} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 13 ({17} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({17} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 17 then 3 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 29
        omega
      · show 3 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 17 ^ D'.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 29 ≤ D' := by
          have h1 := hres 29 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 17 ^ D'.factorization 17 ≤ 17 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((5400 : ℚ) / 4913) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 17 then 3 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 17 then 3 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((5400 : ℚ) / 4913) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 1002252 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({17} : Finset ℕ)), p ^ (fun p => if p = 17 then 3 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({17} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({17} : Finset ℕ)), p ^ (fun p => if p = 17 then 3 else if p = 29 then 1 else 1) p) = 142477 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 1002252 ≤ D := by
        have hED0 : w8Cofactor D 17 * 17 ^ D.factorization 17 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 17)
        have hres0 : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 17 ^ 3 ≤ 17 ^ D.factorization 17 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 17 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 17) * 17 ^ 3 ≤ w8Cofactor D 17 * 17 ^ D.factorization 17 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 1002252 = (12 * 17) * 17 ^ 3 := by norm_num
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
    have hmissD' : ∀ r ∈ ({3, 11, 19, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 11, 19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 11, 19, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 11, 19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11, 19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11, 19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 11, 19, 23, 33, 57, 69, 209, 253, 437, 627, 759, 1311, 4807} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11, 19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11, 19, 23} : Finset ℕ), r) = 14421 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({17} : Finset ℕ)) (w20Kappa 3 ({29} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({17} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17} : Finset ℕ))) ×ˢ ((insert 29 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 29 ({17} : Finset ℕ)) (w20Kappa 11 ({29} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 29 ({17} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17} : Finset ℕ))) ×ˢ ((insert 29 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 29 ({17} : Finset ℕ)) (w20Kappa 19 ({29} : Finset ℕ)) = ((18 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 29 ({17} : Finset ℕ)) 19 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17} : Finset ℕ))) ×ˢ ((insert 29 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 29 ({17} : Finset ℕ)) (w20Kappa 23 ({29} : Finset ℕ)) = ((18 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 29 ({17} : Finset ℕ)) 23 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17} : Finset ℕ))) ×ˢ ((insert 29 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 29 ({17} : Finset ℕ)) (w20Kappa 33 ({29} : Finset ℕ)) = ((540 : ℚ) / 493) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 29 ({17} : Finset ℕ)) 33 = ((1 : ℚ) / 493) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17} : Finset ℕ))) ×ˢ ((insert 29 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(17, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 29 ({17} : Finset ℕ)) (w20Kappa 57 ({29} : Finset ℕ)) = ((540 : ℚ) / 493) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 29 ({17} : Finset ℕ)) 57 = ((1 : ℚ) / 493) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17} : Finset ℕ))) ×ˢ ((insert 29 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = {(17, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 29 ({17} : Finset ℕ)) (w20Kappa 69 ({29} : Finset ℕ)) = ((540 : ℚ) / 493) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 29 ({17} : Finset ℕ)) 69 = ((1 : ℚ) / 493) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17} : Finset ℕ))) ×ˢ ((insert 29 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = {(17, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 29 ({17} : Finset ℕ)) (w20Kappa 209 ({29} : Finset ℕ)) = ((540 : ℚ) / 493) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 29 ({17} : Finset ℕ)) 209 = ((1 : ℚ) / 493) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17} : Finset ℕ))) ×ˢ ((insert 29 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 209 ≤ x.1 * x.2 ∧ x.1 < 209 ∧ x.2 < 209) = {(17, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 29 ({17} : Finset ℕ)) (w20Kappa 253 ({29} : Finset ℕ)) = ((540 : ℚ) / 493) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 29 ({17} : Finset ℕ)) 253 = ((1 : ℚ) / 493) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17} : Finset ℕ))) ×ˢ ((insert 29 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 253 ≤ x.1 * x.2 ∧ x.1 < 253 ∧ x.2 < 253) = {(17, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF9 : w20Fprod (insert 29 ({17} : Finset ℕ)) (w20Kappa 437 ({29} : Finset ℕ)) = ((9210 : ℚ) / 8381) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX9 : w20Cross2 (insert 29 ({17} : Finset ℕ)) 437 = ((1 : ℚ) / 493) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17} : Finset ℕ))) ×ˢ ((insert 29 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 437 ≤ x.1 * x.2 ∧ x.1 < 437 ∧ x.2 < 437) = {(17, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF10 : w20Fprod (insert 29 ({17} : Finset ℕ)) (w20Kappa 627 ({29} : Finset ℕ)) = ((9210 : ℚ) / 8381) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX10 : w20Cross2 (insert 29 ({17} : Finset ℕ)) 627 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17} : Finset ℕ))) ×ˢ ((insert 29 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 627 ≤ x.1 * x.2 ∧ x.1 < 627 ∧ x.2 < 627) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF11 : w20Fprod (insert 29 ({17} : Finset ℕ)) (w20Kappa 759 ({29} : Finset ℕ)) = ((9210 : ℚ) / 8381) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX11 : w20Cross2 (insert 29 ({17} : Finset ℕ)) 759 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17} : Finset ℕ))) ×ˢ ((insert 29 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 759 ≤ x.1 * x.2 ∧ x.1 < 759 ∧ x.2 < 759) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF12 : w20Fprod (insert 29 ({17} : Finset ℕ)) (w20Kappa 1311 ({29} : Finset ℕ)) = ((9210 : ℚ) / 8381) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX12 : w20Cross2 (insert 29 ({17} : Finset ℕ)) 1311 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17} : Finset ℕ))) ×ˢ ((insert 29 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 1311 ≤ x.1 * x.2 ∧ x.1 < 1311 ∧ x.2 < 1311) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF13 : w20Fprod (insert 29 ({17} : Finset ℕ)) (w20Kappa 4807 ({29} : Finset ℕ)) = ((9210 : ℚ) / 8381) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX13 : w20Cross2 (insert 29 ({17} : Finset ℕ)) 4807 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17} : Finset ℕ))) ×ˢ ((insert 29 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 4807 ≤ x.1 * x.2 ∧ x.1 < 4807 ∧ x.2 < 4807) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((5400 : ℚ) / 4913)) + (51 : ℚ) / (1002252 : ℚ) ≤
        ∑ s ∈ ({3, 11, 19, 23, 33, 57, 69, 209, 253, 437, 627, 759, 1311, 4807} : Finset ℕ), (s : ℚ) * (((5400 : ℚ) / 4913) - (w20Fprod (insert 29 ({17} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({17} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8, hF9, hX9, hF10, hX10, hF11, hX11, hF12, hX12, hF13, hX13]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (C := ({29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({17} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({17} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_28 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({19, 23} : Finset ℕ)) :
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
  have hsuppD0 : D.primeFactors = insert q ({19, 23} : Finset ℕ) := by rw [hsuppD, hSeq]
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
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 5 then 1 else if p = 19 then 2 else if p = 23 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 5
        omega
      · show 2 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 19 ^ D'.factorization 19 * 23 ^ D'.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 23 = 5 * 19 ^ D'.factorization 19 := by
          unfold w8Cofactor
          rw [hexpD 23 (haqD 23 (by decide))]
          nth_rewrite 1 [hDeq]
          nth_rewrite 1 [hDeqD']
          rw [show 5 * (19 ^ D'.factorization 19 * 23 ^ D'.factorization 23) =
              23 ^ D'.factorization 23 * (5 * 19 ^ D'.factorization 19) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 23 by norm_num))
        have hbD' : 23 ∣ D' := (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
        have hresb : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right hbD' 5)
        rw [hcof] at hresb
        have hpow : 5 * 19 ^ D'.factorization 19 ≤ 5 * 19 ^ (2 - 1) :=
          Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 19 ^ D'.factorization 19 * 23 ^ D'.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 19 = 5 * 23 ^ D'.factorization 23 := by
          unfold w8Cofactor
          rw [hexpD 19 (haqD 19 (by decide))]
          nth_rewrite 1 [hDeq]
          nth_rewrite 1 [hDeqD']
          rw [show 5 * (19 ^ D'.factorization 19 * 23 ^ D'.factorization 23) =
              19 ^ D'.factorization 19 * (5 * 23 ^ D'.factorization 23) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 19 by norm_num))
        have hbD' : 19 ∣ D' := (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
        have hresb : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right hbD' 5)
        rw [hcof] at hresb
        have hpow : 5 * 23 ^ D'.factorization 23 ≤ 5 * 23 ^ (2 - 1) :=
          Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at hpow hresb
        omega
    have ht : ((1264158 : ℚ) / 954845) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 5 then 1 else if p = 19 then 2 else if p = 23 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 5 then 1 else if p = 19 then 2 else if p = 23 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((1264158 : ℚ) / 954845) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 954845 ≤ D := by
      have hprodle : (∏ p ∈ (insert 5 ({19, 23} : Finset ℕ)), p ^ (fun p => if p = 5 then 1 else if p = 19 then 2 else if p = 23 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 5 ({19, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 5 ({19, 23} : Finset ℕ)), p ^ (fun p => if p = 5 then 1 else if p = 19 then 2 else if p = 23 then 2 else 1) p) = 954845 := by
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
    have hmissD' : ∀ r ∈ ({3, 11, 17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 11, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 11, 17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 11, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11, 17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11, 17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 5)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 11, 17, 33, 51, 187} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11, 17} : Finset ℕ), r) = 561 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 5 ({19, 23} : Finset ℕ)) (w20Kappa 3 ({5} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 5 ({19, 23} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({19, 23} : Finset ℕ))) ×ˢ ((insert 5 ({19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 5 ({19, 23} : Finset ℕ)) (w20Kappa 11 ({5} : Finset ℕ)) = ((6 : ℚ) / 5) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 5 ({19, 23} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({19, 23} : Finset ℕ))) ×ˢ ((insert 5 ({19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 5 ({19, 23} : Finset ℕ)) (w20Kappa 17 ({5} : Finset ℕ)) = ((6 : ℚ) / 5) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 5 ({19, 23} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({19, 23} : Finset ℕ))) ×ˢ ((insert 5 ({19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 5 ({19, 23} : Finset ℕ)) (w20Kappa 33 ({5} : Finset ℕ)) = ((576 : ℚ) / 437) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 5 ({19, 23} : Finset ℕ)) 33 = ((47 : ℚ) / 2185) := by
      unfold w20Cross2
      rw [show (((insert 5 ({19, 23} : Finset ℕ))) ×ˢ ((insert 5 ({19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(19, 23), (5, 19), (5, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 5 ({19, 23} : Finset ℕ)) (w20Kappa 51 ({5} : Finset ℕ)) = ((576 : ℚ) / 437) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 5 ({19, 23} : Finset ℕ)) 51 = ((47 : ℚ) / 2185) := by
      unfold w20Cross2
      rw [show (((insert 5 ({19, 23} : Finset ℕ))) ×ˢ ((insert 5 ({19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(19, 23), (5, 19), (5, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 5 ({19, 23} : Finset ℕ)) (w20Kappa 187 ({5} : Finset ℕ)) = ((576 : ℚ) / 437) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 5 ({19, 23} : Finset ℕ)) 187 = ((1 : ℚ) / 437) := by
      unfold w20Cross2
      rw [show (((insert 5 ({19, 23} : Finset ℕ))) ×ˢ ((insert 5 ({19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = {(19, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((1264158 : ℚ) / 954845)) + (51 : ℚ) / (954845 : ℚ) ≤
        ∑ s ∈ ({3, 11, 17, 33, 51, 187} : Finset ℕ), (s : ℚ) * (((1264158 : ℚ) / 954845) - (w20Fprod (insert 5 ({19, 23} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({19, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (C := ({5} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 5 ({19, 23} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({19, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 7 then 1 else if p = 19 then 2 else if p = 23 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 7
        omega
      · show 2 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 19 ^ D'.factorization 19 * 23 ^ D'.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 23 = 7 * 19 ^ D'.factorization 19 := by
          unfold w8Cofactor
          rw [hexpD 23 (haqD 23 (by decide))]
          nth_rewrite 1 [hDeq]
          nth_rewrite 1 [hDeqD']
          rw [show 7 * (19 ^ D'.factorization 19 * 23 ^ D'.factorization 23) =
              23 ^ D'.factorization 23 * (7 * 19 ^ D'.factorization 19) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 23 by norm_num))
        have hbD' : 23 ∣ D' := (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
        have hresb : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right hbD' 7)
        rw [hcof] at hresb
        have hpow : 7 * 19 ^ D'.factorization 19 ≤ 7 * 19 ^ (2 - 1) :=
          Nat.mul_le_mul_left 7 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 19 ^ D'.factorization 19 * 23 ^ D'.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 19 = 7 * 23 ^ D'.factorization 23 := by
          unfold w8Cofactor
          rw [hexpD 19 (haqD 19 (by decide))]
          nth_rewrite 1 [hDeq]
          nth_rewrite 1 [hDeqD']
          rw [show 7 * (19 ^ D'.factorization 19 * 23 ^ D'.factorization 23) =
              19 ^ D'.factorization 19 * (7 * 23 ^ D'.factorization 23) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 19 by norm_num))
        have hbD' : 19 ∣ D' := (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
        have hresb : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right hbD' 7)
        rw [hcof] at hresb
        have hpow : 7 * 23 ^ D'.factorization 23 ≤ 7 * 23 ^ (2 - 1) :=
          Nat.mul_le_mul_left 7 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at hpow hresb
        omega
    have ht : ((240792 : ℚ) / 190969) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 7 then 1 else if p = 19 then 2 else if p = 23 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 7 ({19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 7 then 1 else if p = 19 then 2 else if p = 23 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((240792 : ℚ) / 190969) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 1336783 ≤ D := by
      have hprodle : (∏ p ∈ (insert 7 ({19, 23} : Finset ℕ)), p ^ (fun p => if p = 7 then 1 else if p = 19 then 2 else if p = 23 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 7 ({19, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 7 ({19, 23} : Finset ℕ)), p ^ (fun p => if p = 7 then 1 else if p = 19 then 2 else if p = 23 then 2 else 1) p) = 1336783 := by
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
    have hmissD' : ∀ r ∈ ({3, 11, 17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 11, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 11, 17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 11, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11, 17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11, 17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 7)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 11, 17, 33, 51, 187} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11, 17} : Finset ℕ), r) = 561 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 7 ({19, 23} : Finset ℕ)) (w20Kappa 3 ({7} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 7 ({19, 23} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 7 ({19, 23} : Finset ℕ))) ×ˢ ((insert 7 ({19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 7 ({19, 23} : Finset ℕ)) (w20Kappa 11 ({7} : Finset ℕ)) = ((8 : ℚ) / 7) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 7 ({19, 23} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 7 ({19, 23} : Finset ℕ))) ×ˢ ((insert 7 ({19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 7 ({19, 23} : Finset ℕ)) (w20Kappa 17 ({7} : Finset ℕ)) = ((8 : ℚ) / 7) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 7 ({19, 23} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 7 ({19, 23} : Finset ℕ))) ×ˢ ((insert 7 ({19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 7 ({19, 23} : Finset ℕ)) (w20Kappa 33 ({7} : Finset ℕ)) = ((3840 : ℚ) / 3059) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 7 ({19, 23} : Finset ℕ)) 33 = ((7 : ℚ) / 437) := by
      unfold w20Cross2
      rw [show (((insert 7 ({19, 23} : Finset ℕ))) ×ˢ ((insert 7 ({19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(19, 23), (7, 19), (7, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 7 ({19, 23} : Finset ℕ)) (w20Kappa 51 ({7} : Finset ℕ)) = ((3840 : ℚ) / 3059) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 7 ({19, 23} : Finset ℕ)) 51 = ((7 : ℚ) / 437) := by
      unfold w20Cross2
      rw [show (((insert 7 ({19, 23} : Finset ℕ))) ×ˢ ((insert 7 ({19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(19, 23), (7, 19), (7, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 7 ({19, 23} : Finset ℕ)) (w20Kappa 187 ({7} : Finset ℕ)) = ((3840 : ℚ) / 3059) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 7 ({19, 23} : Finset ℕ)) 187 = ((1 : ℚ) / 437) := by
      unfold w20Cross2
      rw [show (((insert 7 ({19, 23} : Finset ℕ))) ×ˢ ((insert 7 ({19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = {(19, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((240792 : ℚ) / 190969)) + (51 : ℚ) / (1336783 : ℚ) ≤
        ∑ s ∈ ({3, 11, 17, 33, 51, 187} : Finset ℕ), (s : ℚ) * (((240792 : ℚ) / 190969) - (w20Fprod (insert 7 ({19, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({19, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (C := ({7} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 7 ({19, 23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({19, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 13 then 1 else if p = 19 then 2 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 13
        omega
      · show 2 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 19 ^ D'.factorization 19 * 23 ^ D'.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 23 = 13 * 19 ^ D'.factorization 19 := by
          unfold w8Cofactor
          rw [hexpD 23 (haqD 23 (by decide))]
          nth_rewrite 1 [hDeq]
          nth_rewrite 1 [hDeqD']
          rw [show 13 * (19 ^ D'.factorization 19 * 23 ^ D'.factorization 23) =
              23 ^ D'.factorization 23 * (13 * 19 ^ D'.factorization 19) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 23 by norm_num))
        have hbD' : 23 ∣ D' := (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
        have hresb : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right hbD' 13)
        rw [hcof] at hresb
        have hpow : 13 * 19 ^ D'.factorization 19 ≤ 13 * 19 ^ (2 - 1) :=
          Nat.mul_le_mul_left 13 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at hpow hresb
        omega
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((128016 : ℚ) / 107939) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 13 then 1 else if p = 19 then 2 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 13 ({19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 13 then 1 else if p = 19 then 2 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((128016 : ℚ) / 107939) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 107939 ≤ D := by
      have hprodle : (∏ p ∈ (insert 13 ({19, 23} : Finset ℕ)), p ^ (fun p => if p = 13 then 1 else if p = 19 then 2 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 13 ({19, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 13 ({19, 23} : Finset ℕ)), p ^ (fun p => if p = 13 then 1 else if p = 19 then 2 else if p = 23 then 1 else 1) p) = 107939 := by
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
    have hmissD' : ∀ r ∈ ({3, 11, 17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 11, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 11, 17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 11, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11, 17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11, 17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 13)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 11, 17, 33, 51, 187} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11, 17} : Finset ℕ), r) = 561 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 13 ({19, 23} : Finset ℕ)) (w20Kappa 3 ({13} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 13 ({19, 23} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({19, 23} : Finset ℕ))) ×ˢ ((insert 13 ({19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 13 ({19, 23} : Finset ℕ)) (w20Kappa 11 ({13} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 13 ({19, 23} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({19, 23} : Finset ℕ))) ×ˢ ((insert 13 ({19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 13 ({19, 23} : Finset ℕ)) (w20Kappa 17 ({13} : Finset ℕ)) = ((14 : ℚ) / 13) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 13 ({19, 23} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({19, 23} : Finset ℕ))) ×ˢ ((insert 13 ({19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 13 ({19, 23} : Finset ℕ)) (w20Kappa 33 ({13} : Finset ℕ)) = ((6720 : ℚ) / 5681) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 13 ({19, 23} : Finset ℕ)) 33 = ((55 : ℚ) / 5681) := by
      unfold w20Cross2
      rw [show (((insert 13 ({19, 23} : Finset ℕ))) ×ˢ ((insert 13 ({19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(19, 23), (13, 19), (13, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 13 ({19, 23} : Finset ℕ)) (w20Kappa 51 ({13} : Finset ℕ)) = ((6720 : ℚ) / 5681) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 13 ({19, 23} : Finset ℕ)) 51 = ((55 : ℚ) / 5681) := by
      unfold w20Cross2
      rw [show (((insert 13 ({19, 23} : Finset ℕ))) ×ˢ ((insert 13 ({19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(19, 23), (13, 19), (13, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 13 ({19, 23} : Finset ℕ)) (w20Kappa 187 ({13} : Finset ℕ)) = ((6720 : ℚ) / 5681) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 13 ({19, 23} : Finset ℕ)) 187 = ((55 : ℚ) / 5681) := by
      unfold w20Cross2
      rw [show (((insert 13 ({19, 23} : Finset ℕ))) ×ˢ ((insert 13 ({19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = {(19, 23), (13, 19), (13, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((128016 : ℚ) / 107939)) + (51 : ℚ) / (107939 : ℚ) ≤
        ∑ s ∈ ({3, 11, 17, 33, 51, 187} : Finset ℕ), (s : ℚ) * (((128016 : ℚ) / 107939) - (w20Fprod (insert 13 ({19, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({19, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (C := ({13} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 13 ({19, 23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({19, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 29
        omega
      · show 1 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((14400 : ℚ) / 12673) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({19, 23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((14400 : ℚ) / 12673) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 12673 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({19, 23} : Finset ℕ)), p ^ (fun p => if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({19, 23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({19, 23} : Finset ℕ)), p ^ (fun p => if p = 19 then 1 else if p = 23 then 1 else if p = 29 then 1 else 1) p) = 12673 := by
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
    have hmissD' : ∀ r ∈ ({3, 11, 17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 11, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 11, 17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 11, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11, 17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11, 17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 11, 17, 33, 51, 187} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11, 17} : Finset ℕ), r) = 561 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({19, 23} : Finset ℕ)) (w20Kappa 3 ({29} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({19, 23} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({19, 23} : Finset ℕ))) ×ˢ ((insert 29 ({19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 29 ({19, 23} : Finset ℕ)) (w20Kappa 11 ({29} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 29 ({19, 23} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({19, 23} : Finset ℕ))) ×ˢ ((insert 29 ({19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 29 ({19, 23} : Finset ℕ)) (w20Kappa 17 ({29} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 29 ({19, 23} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({19, 23} : Finset ℕ))) ×ˢ ((insert 29 ({19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 29 ({19, 23} : Finset ℕ)) (w20Kappa 33 ({29} : Finset ℕ)) = ((14400 : ℚ) / 12673) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 29 ({19, 23} : Finset ℕ)) 33 = ((71 : ℚ) / 12673) := by
      unfold w20Cross2
      rw [show (((insert 29 ({19, 23} : Finset ℕ))) ×ˢ ((insert 29 ({19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(19, 23), (19, 29), (23, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 29 ({19, 23} : Finset ℕ)) (w20Kappa 51 ({29} : Finset ℕ)) = ((14400 : ℚ) / 12673) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 29 ({19, 23} : Finset ℕ)) 51 = ((71 : ℚ) / 12673) := by
      unfold w20Cross2
      rw [show (((insert 29 ({19, 23} : Finset ℕ))) ×ˢ ((insert 29 ({19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(19, 23), (19, 29), (23, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 29 ({19, 23} : Finset ℕ)) (w20Kappa 187 ({29} : Finset ℕ)) = ((14400 : ℚ) / 12673) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 29 ({19, 23} : Finset ℕ)) 187 = ((71 : ℚ) / 12673) := by
      unfold w20Cross2
      rw [show (((insert 29 ({19, 23} : Finset ℕ))) ×ˢ ((insert 29 ({19, 23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = {(19, 23), (19, 29), (23, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((14400 : ℚ) / 12673)) + (51 : ℚ) / (12673 : ℚ) ≤
        ∑ s ∈ ({3, 11, 17, 33, 51, 187} : Finset ℕ), (s : ℚ) * (((14400 : ℚ) / 12673) - (w20Fprod (insert 29 ({19, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({19, 23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (C := ({29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({19, 23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({19, 23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_29 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({19} : Finset ℕ)) :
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
  have hsuppD0 : D.primeFactors = insert q ({19} : Finset ℕ) := by rw [hsuppD, hSeq]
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
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 5 then 1 else if p = 19 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 5
        omega
      · show 2 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 19 ^ D'.factorization 19 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 5 ≤ D' := by
          have h1 := hres 5 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 19 ^ D'.factorization 19 ≤ 19 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((2286 : ℚ) / 1805) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 5 then 1 else if p = 19 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 5 then 1 else if p = 19 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((2286 : ℚ) / 1805) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 82308 ≤ D := by
      have hprodle : (∏ p ∈ (insert 5 ({19} : Finset ℕ)), p ^ (fun p => if p = 5 then 1 else if p = 19 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 5 ({19} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 5 ({19} : Finset ℕ)), p ^ (fun p => if p = 5 then 1 else if p = 19 then 2 else 1) p) = 1805 := by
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
    have hmissD' : ∀ r ∈ ({3, 11, 17, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 11, 17, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 11, 17, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 11, 17, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11, 17, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11, 17, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 5)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 11, 17, 23, 33, 51, 69, 187, 253} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11, 17, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11, 17, 23} : Finset ℕ), r) = 12903 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 5 ({19} : Finset ℕ)) (w20Kappa 3 ({5} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 5 ({19} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({19} : Finset ℕ))) ×ˢ ((insert 5 ({19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 5 ({19} : Finset ℕ)) (w20Kappa 11 ({5} : Finset ℕ)) = ((6 : ℚ) / 5) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 5 ({19} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({19} : Finset ℕ))) ×ˢ ((insert 5 ({19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 5 ({19} : Finset ℕ)) (w20Kappa 17 ({5} : Finset ℕ)) = ((6 : ℚ) / 5) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 5 ({19} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({19} : Finset ℕ))) ×ˢ ((insert 5 ({19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 5 ({19} : Finset ℕ)) (w20Kappa 23 ({5} : Finset ℕ)) = ((24 : ℚ) / 19) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 5 ({19} : Finset ℕ)) 23 = ((1 : ℚ) / 95) := by
      unfold w20Cross2
      rw [show (((insert 5 ({19} : Finset ℕ))) ×ˢ ((insert 5 ({19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(5, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 5 ({19} : Finset ℕ)) (w20Kappa 33 ({5} : Finset ℕ)) = ((24 : ℚ) / 19) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 5 ({19} : Finset ℕ)) 33 = ((1 : ℚ) / 95) := by
      unfold w20Cross2
      rw [show (((insert 5 ({19} : Finset ℕ))) ×ˢ ((insert 5 ({19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(5, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 5 ({19} : Finset ℕ)) (w20Kappa 51 ({5} : Finset ℕ)) = ((24 : ℚ) / 19) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 5 ({19} : Finset ℕ)) 51 = ((1 : ℚ) / 95) := by
      unfold w20Cross2
      rw [show (((insert 5 ({19} : Finset ℕ))) ×ˢ ((insert 5 ({19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(5, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 5 ({19} : Finset ℕ)) (w20Kappa 69 ({5} : Finset ℕ)) = ((24 : ℚ) / 19) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 5 ({19} : Finset ℕ)) 69 = ((1 : ℚ) / 95) := by
      unfold w20Cross2
      rw [show (((insert 5 ({19} : Finset ℕ))) ×ˢ ((insert 5 ({19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = {(5, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 5 ({19} : Finset ℕ)) (w20Kappa 187 ({5} : Finset ℕ)) = ((24 : ℚ) / 19) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 5 ({19} : Finset ℕ)) 187 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({19} : Finset ℕ))) ×ˢ ((insert 5 ({19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 5 ({19} : Finset ℕ)) (w20Kappa 253 ({5} : Finset ℕ)) = ((24 : ℚ) / 19) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 5 ({19} : Finset ℕ)) 253 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({19} : Finset ℕ))) ×ˢ ((insert 5 ({19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 253 ≤ x.1 * x.2 ∧ x.1 < 253 ∧ x.2 < 253) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((2286 : ℚ) / 1805)) + (51 : ℚ) / (82308 : ℚ) ≤
        ∑ s ∈ ({3, 11, 17, 23, 33, 51, 69, 187, 253} : Finset ℕ), (s : ℚ) * (((2286 : ℚ) / 1805) - (w20Fprod (insert 5 ({19} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({19} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (C := ({5} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 5 ({19} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({19} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 7 then 1 else if p = 19 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 7
        omega
      · show 2 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 19 ^ D'.factorization 19 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 7 ≤ D' := by
          have h1 := hres 7 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 19 ^ D'.factorization 19 ≤ 19 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((3048 : ℚ) / 2527) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 7 then 1 else if p = 19 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 7 ({19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 7 then 1 else if p = 19 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((3048 : ℚ) / 2527) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 82308 ≤ D := by
      have hprodle : (∏ p ∈ (insert 7 ({19} : Finset ℕ)), p ^ (fun p => if p = 7 then 1 else if p = 19 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 7 ({19} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 7 ({19} : Finset ℕ)), p ^ (fun p => if p = 7 then 1 else if p = 19 then 2 else 1) p) = 2527 := by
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
    have hmissD' : ∀ r ∈ ({3, 11, 17, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 11, 17, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 11, 17, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 11, 17, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11, 17, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11, 17, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 7)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 11, 17, 23, 33, 51, 69, 187, 253} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11, 17, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11, 17, 23} : Finset ℕ), r) = 12903 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 7 ({19} : Finset ℕ)) (w20Kappa 3 ({7} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 7 ({19} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 7 ({19} : Finset ℕ))) ×ˢ ((insert 7 ({19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 7 ({19} : Finset ℕ)) (w20Kappa 11 ({7} : Finset ℕ)) = ((8 : ℚ) / 7) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 7 ({19} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 7 ({19} : Finset ℕ))) ×ˢ ((insert 7 ({19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 7 ({19} : Finset ℕ)) (w20Kappa 17 ({7} : Finset ℕ)) = ((8 : ℚ) / 7) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 7 ({19} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 7 ({19} : Finset ℕ))) ×ˢ ((insert 7 ({19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 7 ({19} : Finset ℕ)) (w20Kappa 23 ({7} : Finset ℕ)) = ((160 : ℚ) / 133) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 7 ({19} : Finset ℕ)) 23 = ((1 : ℚ) / 133) := by
      unfold w20Cross2
      rw [show (((insert 7 ({19} : Finset ℕ))) ×ˢ ((insert 7 ({19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(7, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 7 ({19} : Finset ℕ)) (w20Kappa 33 ({7} : Finset ℕ)) = ((160 : ℚ) / 133) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 7 ({19} : Finset ℕ)) 33 = ((1 : ℚ) / 133) := by
      unfold w20Cross2
      rw [show (((insert 7 ({19} : Finset ℕ))) ×ˢ ((insert 7 ({19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(7, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 7 ({19} : Finset ℕ)) (w20Kappa 51 ({7} : Finset ℕ)) = ((160 : ℚ) / 133) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 7 ({19} : Finset ℕ)) 51 = ((1 : ℚ) / 133) := by
      unfold w20Cross2
      rw [show (((insert 7 ({19} : Finset ℕ))) ×ˢ ((insert 7 ({19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(7, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 7 ({19} : Finset ℕ)) (w20Kappa 69 ({7} : Finset ℕ)) = ((160 : ℚ) / 133) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 7 ({19} : Finset ℕ)) 69 = ((1 : ℚ) / 133) := by
      unfold w20Cross2
      rw [show (((insert 7 ({19} : Finset ℕ))) ×ˢ ((insert 7 ({19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = {(7, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 7 ({19} : Finset ℕ)) (w20Kappa 187 ({7} : Finset ℕ)) = ((160 : ℚ) / 133) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 7 ({19} : Finset ℕ)) 187 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 7 ({19} : Finset ℕ))) ×ˢ ((insert 7 ({19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 7 ({19} : Finset ℕ)) (w20Kappa 253 ({7} : Finset ℕ)) = ((160 : ℚ) / 133) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 7 ({19} : Finset ℕ)) 253 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 7 ({19} : Finset ℕ))) ×ˢ ((insert 7 ({19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 253 ≤ x.1 * x.2 ∧ x.1 < 253 ∧ x.2 < 253) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((3048 : ℚ) / 2527)) + (51 : ℚ) / (82308 : ℚ) ≤
        ∑ s ∈ ({3, 11, 17, 23, 33, 51, 69, 187, 253} : Finset ℕ), (s : ℚ) * (((3048 : ℚ) / 2527) - (w20Fprod (insert 7 ({19} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({19} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (C := ({7} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 7 ({19} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({19} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 13 then 1 else if p = 19 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 13
        omega
      · show 2 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 19 ^ D'.factorization 19 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 13 ≤ D' := by
          have h1 := hres 13 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 19 ^ D'.factorization 19 ≤ 19 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((5334 : ℚ) / 4693) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 13 then 1 else if p = 19 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 13 ({19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 13 then 1 else if p = 19 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((5334 : ℚ) / 4693) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 82308 ≤ D := by
      have hprodle : (∏ p ∈ (insert 13 ({19} : Finset ℕ)), p ^ (fun p => if p = 13 then 1 else if p = 19 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 13 ({19} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 13 ({19} : Finset ℕ)), p ^ (fun p => if p = 13 then 1 else if p = 19 then 2 else 1) p) = 4693 := by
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
    have hmissD' : ∀ r ∈ ({3, 11, 17, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 11, 17, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 11, 17, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 11, 17, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11, 17, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11, 17, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 13)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 11, 17, 23, 33, 51, 69, 187, 253} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11, 17, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11, 17, 23} : Finset ℕ), r) = 12903 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 13 ({19} : Finset ℕ)) (w20Kappa 3 ({13} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 13 ({19} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({19} : Finset ℕ))) ×ˢ ((insert 13 ({19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 13 ({19} : Finset ℕ)) (w20Kappa 11 ({13} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 13 ({19} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({19} : Finset ℕ))) ×ˢ ((insert 13 ({19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 13 ({19} : Finset ℕ)) (w20Kappa 17 ({13} : Finset ℕ)) = ((14 : ℚ) / 13) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 13 ({19} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({19} : Finset ℕ))) ×ˢ ((insert 13 ({19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 13 ({19} : Finset ℕ)) (w20Kappa 23 ({13} : Finset ℕ)) = ((280 : ℚ) / 247) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 13 ({19} : Finset ℕ)) 23 = ((1 : ℚ) / 247) := by
      unfold w20Cross2
      rw [show (((insert 13 ({19} : Finset ℕ))) ×ˢ ((insert 13 ({19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(13, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 13 ({19} : Finset ℕ)) (w20Kappa 33 ({13} : Finset ℕ)) = ((280 : ℚ) / 247) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 13 ({19} : Finset ℕ)) 33 = ((1 : ℚ) / 247) := by
      unfold w20Cross2
      rw [show (((insert 13 ({19} : Finset ℕ))) ×ˢ ((insert 13 ({19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(13, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 13 ({19} : Finset ℕ)) (w20Kappa 51 ({13} : Finset ℕ)) = ((280 : ℚ) / 247) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 13 ({19} : Finset ℕ)) 51 = ((1 : ℚ) / 247) := by
      unfold w20Cross2
      rw [show (((insert 13 ({19} : Finset ℕ))) ×ˢ ((insert 13 ({19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(13, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 13 ({19} : Finset ℕ)) (w20Kappa 69 ({13} : Finset ℕ)) = ((280 : ℚ) / 247) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 13 ({19} : Finset ℕ)) 69 = ((1 : ℚ) / 247) := by
      unfold w20Cross2
      rw [show (((insert 13 ({19} : Finset ℕ))) ×ˢ ((insert 13 ({19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = {(13, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 13 ({19} : Finset ℕ)) (w20Kappa 187 ({13} : Finset ℕ)) = ((280 : ℚ) / 247) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 13 ({19} : Finset ℕ)) 187 = ((1 : ℚ) / 247) := by
      unfold w20Cross2
      rw [show (((insert 13 ({19} : Finset ℕ))) ×ˢ ((insert 13 ({19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = {(13, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 13 ({19} : Finset ℕ)) (w20Kappa 253 ({13} : Finset ℕ)) = ((280 : ℚ) / 247) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 13 ({19} : Finset ℕ)) 253 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({19} : Finset ℕ))) ×ˢ ((insert 13 ({19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 253 ≤ x.1 * x.2 ∧ x.1 < 253 ∧ x.2 < 253) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((5334 : ℚ) / 4693)) + (51 : ℚ) / (82308 : ℚ) ≤
        ∑ s ∈ ({3, 11, 17, 23, 33, 51, 69, 187, 253} : Finset ℕ), (s : ℚ) * (((5334 : ℚ) / 4693) - (w20Fprod (insert 13 ({19} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({19} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (C := ({13} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 13 ({19} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({19} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 19 then 2 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 29
        omega
      · show 2 ≤ D.factorization 19
        rw [hexpD 19 (haqD 19 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 19 ^ D'.factorization 19 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 29 ≤ D' := by
          have h1 := hres 29 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 19 ^ D'.factorization 19 ≤ 19 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((11430 : ℚ) / 10469) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 19 then 2 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({19} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 19 then 2 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((11430 : ℚ) / 10469) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 82308 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({19} : Finset ℕ)), p ^ (fun p => if p = 19 then 2 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({19} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({19} : Finset ℕ)), p ^ (fun p => if p = 19 then 2 else if p = 29 then 1 else 1) p) = 10469 := by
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
    have hmissD' : ∀ r ∈ ({3, 11, 17, 23} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 11, 17, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 11, 17, 23} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 11, 17, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11, 17, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11, 17, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 11, 17, 23, 33, 51, 69, 187, 253, 391} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11, 17, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11, 17, 23} : Finset ℕ), r) = 12903 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({19} : Finset ℕ)) (w20Kappa 3 ({29} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({19} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({19} : Finset ℕ))) ×ˢ ((insert 29 ({19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 29 ({19} : Finset ℕ)) (w20Kappa 11 ({29} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 29 ({19} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({19} : Finset ℕ))) ×ˢ ((insert 29 ({19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 29 ({19} : Finset ℕ)) (w20Kappa 17 ({29} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 29 ({19} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({19} : Finset ℕ))) ×ˢ ((insert 29 ({19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 29 ({19} : Finset ℕ)) (w20Kappa 23 ({29} : Finset ℕ)) = ((20 : ℚ) / 19) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 29 ({19} : Finset ℕ)) 23 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({19} : Finset ℕ))) ×ˢ ((insert 29 ({19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 29 ({19} : Finset ℕ)) (w20Kappa 33 ({29} : Finset ℕ)) = ((600 : ℚ) / 551) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 29 ({19} : Finset ℕ)) 33 = ((1 : ℚ) / 551) := by
      unfold w20Cross2
      rw [show (((insert 29 ({19} : Finset ℕ))) ×ˢ ((insert 29 ({19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(19, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 29 ({19} : Finset ℕ)) (w20Kappa 51 ({29} : Finset ℕ)) = ((600 : ℚ) / 551) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 29 ({19} : Finset ℕ)) 51 = ((1 : ℚ) / 551) := by
      unfold w20Cross2
      rw [show (((insert 29 ({19} : Finset ℕ))) ×ˢ ((insert 29 ({19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(19, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 29 ({19} : Finset ℕ)) (w20Kappa 69 ({29} : Finset ℕ)) = ((600 : ℚ) / 551) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 29 ({19} : Finset ℕ)) 69 = ((1 : ℚ) / 551) := by
      unfold w20Cross2
      rw [show (((insert 29 ({19} : Finset ℕ))) ×ˢ ((insert 29 ({19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = {(19, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 29 ({19} : Finset ℕ)) (w20Kappa 187 ({29} : Finset ℕ)) = ((600 : ℚ) / 551) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 29 ({19} : Finset ℕ)) 187 = ((1 : ℚ) / 551) := by
      unfold w20Cross2
      rw [show (((insert 29 ({19} : Finset ℕ))) ×ˢ ((insert 29 ({19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = {(19, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 29 ({19} : Finset ℕ)) (w20Kappa 253 ({29} : Finset ℕ)) = ((600 : ℚ) / 551) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 29 ({19} : Finset ℕ)) 253 = ((1 : ℚ) / 551) := by
      unfold w20Cross2
      rw [show (((insert 29 ({19} : Finset ℕ))) ×ˢ ((insert 29 ({19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 253 ≤ x.1 * x.2 ∧ x.1 < 253 ∧ x.2 < 253) = {(19, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF9 : w20Fprod (insert 29 ({19} : Finset ℕ)) (w20Kappa 391 ({29} : Finset ℕ)) = ((11430 : ℚ) / 10469) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX9 : w20Cross2 (insert 29 ({19} : Finset ℕ)) 391 = ((1 : ℚ) / 551) := by
      unfold w20Cross2
      rw [show (((insert 29 ({19} : Finset ℕ))) ×ˢ ((insert 29 ({19} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 391 ≤ x.1 * x.2 ∧ x.1 < 391 ∧ x.2 < 391) = {(19, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((11430 : ℚ) / 10469)) + (51 : ℚ) / (82308 : ℚ) ≤
        ∑ s ∈ ({3, 11, 17, 23, 33, 51, 69, 187, 253, 391} : Finset ℕ), (s : ℚ) * (((11430 : ℚ) / 10469) - (w20Fprod (insert 29 ({19} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({19} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8, hF9, hX9]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (C := ({29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({19} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({19} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_30 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({23} : Finset ℕ)) :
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
  have hsuppD0 : D.primeFactors = insert q ({23} : Finset ℕ) := by rw [hsuppD, hSeq]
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
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 5 then 1 else if p = 23 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 5
        omega
      · show 2 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 23 ^ D'.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 5 ≤ D' := by
          have h1 := hres 5 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 23 ^ D'.factorization 23 ≤ 23 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((3318 : ℚ) / 2645) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 5 then 1 else if p = 23 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 5 then 1 else if p = 23 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((3318 : ℚ) / 2645) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 146004 ≤ D := by
      have hprodle : (∏ p ∈ (insert 5 ({23} : Finset ℕ)), p ^ (fun p => if p = 5 then 1 else if p = 23 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 5 ({23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 5 ({23} : Finset ℕ)), p ^ (fun p => if p = 5 then 1 else if p = 23 then 2 else 1) p) = 2645 := by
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
    have hmissD' : ∀ r ∈ ({3, 11, 17, 19} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 11, 17, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 11, 17, 19} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 11, 17, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11, 17, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11, 17, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 5)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 11, 17, 19, 33, 51, 57, 187, 209, 323} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11, 17, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11, 17, 19} : Finset ℕ), r) = 10659 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 5 ({23} : Finset ℕ)) (w20Kappa 3 ({5} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 5 ({23} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({23} : Finset ℕ))) ×ˢ ((insert 5 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 5 ({23} : Finset ℕ)) (w20Kappa 11 ({5} : Finset ℕ)) = ((6 : ℚ) / 5) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 5 ({23} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({23} : Finset ℕ))) ×ˢ ((insert 5 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 5 ({23} : Finset ℕ)) (w20Kappa 17 ({5} : Finset ℕ)) = ((6 : ℚ) / 5) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 5 ({23} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({23} : Finset ℕ))) ×ˢ ((insert 5 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 5 ({23} : Finset ℕ)) (w20Kappa 19 ({5} : Finset ℕ)) = ((6 : ℚ) / 5) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 5 ({23} : Finset ℕ)) 19 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({23} : Finset ℕ))) ×ˢ ((insert 5 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 5 ({23} : Finset ℕ)) (w20Kappa 33 ({5} : Finset ℕ)) = ((144 : ℚ) / 115) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 5 ({23} : Finset ℕ)) 33 = ((1 : ℚ) / 115) := by
      unfold w20Cross2
      rw [show (((insert 5 ({23} : Finset ℕ))) ×ˢ ((insert 5 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(5, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 5 ({23} : Finset ℕ)) (w20Kappa 51 ({5} : Finset ℕ)) = ((144 : ℚ) / 115) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 5 ({23} : Finset ℕ)) 51 = ((1 : ℚ) / 115) := by
      unfold w20Cross2
      rw [show (((insert 5 ({23} : Finset ℕ))) ×ˢ ((insert 5 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(5, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 5 ({23} : Finset ℕ)) (w20Kappa 57 ({5} : Finset ℕ)) = ((144 : ℚ) / 115) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 5 ({23} : Finset ℕ)) 57 = ((1 : ℚ) / 115) := by
      unfold w20Cross2
      rw [show (((insert 5 ({23} : Finset ℕ))) ×ˢ ((insert 5 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = {(5, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 5 ({23} : Finset ℕ)) (w20Kappa 187 ({5} : Finset ℕ)) = ((144 : ℚ) / 115) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 5 ({23} : Finset ℕ)) 187 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({23} : Finset ℕ))) ×ˢ ((insert 5 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 5 ({23} : Finset ℕ)) (w20Kappa 209 ({5} : Finset ℕ)) = ((144 : ℚ) / 115) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 5 ({23} : Finset ℕ)) 209 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({23} : Finset ℕ))) ×ˢ ((insert 5 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 209 ≤ x.1 * x.2 ∧ x.1 < 209 ∧ x.2 < 209) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF9 : w20Fprod (insert 5 ({23} : Finset ℕ)) (w20Kappa 323 ({5} : Finset ℕ)) = ((144 : ℚ) / 115) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX9 : w20Cross2 (insert 5 ({23} : Finset ℕ)) 323 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({23} : Finset ℕ))) ×ˢ ((insert 5 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 323 ≤ x.1 * x.2 ∧ x.1 < 323 ∧ x.2 < 323) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((3318 : ℚ) / 2645)) + (51 : ℚ) / (146004 : ℚ) ≤
        ∑ s ∈ ({3, 11, 17, 19, 33, 51, 57, 187, 209, 323} : Finset ℕ), (s : ℚ) * (((3318 : ℚ) / 2645) - (w20Fprod (insert 5 ({23} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8, hF9, hX9]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (C := ({5} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 5 ({23} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 7 then 1 else if p = 23 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 7
        omega
      · show 2 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 23 ^ D'.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 7 ≤ D' := by
          have h1 := hres 7 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 23 ^ D'.factorization 23 ≤ 23 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((632 : ℚ) / 529) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 7 then 1 else if p = 23 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 7 ({23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 7 then 1 else if p = 23 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((632 : ℚ) / 529) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 146004 ≤ D := by
      have hprodle : (∏ p ∈ (insert 7 ({23} : Finset ℕ)), p ^ (fun p => if p = 7 then 1 else if p = 23 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 7 ({23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 7 ({23} : Finset ℕ)), p ^ (fun p => if p = 7 then 1 else if p = 23 then 2 else 1) p) = 3703 := by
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
    have hmissD' : ∀ r ∈ ({3, 11, 17, 19} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 11, 17, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 11, 17, 19} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 11, 17, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11, 17, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11, 17, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 7)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 11, 17, 19, 33, 51, 57, 187, 209, 323} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11, 17, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11, 17, 19} : Finset ℕ), r) = 10659 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 7 ({23} : Finset ℕ)) (w20Kappa 3 ({7} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 7 ({23} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 7 ({23} : Finset ℕ))) ×ˢ ((insert 7 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 7 ({23} : Finset ℕ)) (w20Kappa 11 ({7} : Finset ℕ)) = ((8 : ℚ) / 7) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 7 ({23} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 7 ({23} : Finset ℕ))) ×ˢ ((insert 7 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 7 ({23} : Finset ℕ)) (w20Kappa 17 ({7} : Finset ℕ)) = ((8 : ℚ) / 7) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 7 ({23} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 7 ({23} : Finset ℕ))) ×ˢ ((insert 7 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 7 ({23} : Finset ℕ)) (w20Kappa 19 ({7} : Finset ℕ)) = ((8 : ℚ) / 7) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 7 ({23} : Finset ℕ)) 19 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 7 ({23} : Finset ℕ))) ×ˢ ((insert 7 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 7 ({23} : Finset ℕ)) (w20Kappa 33 ({7} : Finset ℕ)) = ((192 : ℚ) / 161) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 7 ({23} : Finset ℕ)) 33 = ((1 : ℚ) / 161) := by
      unfold w20Cross2
      rw [show (((insert 7 ({23} : Finset ℕ))) ×ˢ ((insert 7 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(7, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 7 ({23} : Finset ℕ)) (w20Kappa 51 ({7} : Finset ℕ)) = ((192 : ℚ) / 161) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 7 ({23} : Finset ℕ)) 51 = ((1 : ℚ) / 161) := by
      unfold w20Cross2
      rw [show (((insert 7 ({23} : Finset ℕ))) ×ˢ ((insert 7 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(7, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 7 ({23} : Finset ℕ)) (w20Kappa 57 ({7} : Finset ℕ)) = ((192 : ℚ) / 161) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 7 ({23} : Finset ℕ)) 57 = ((1 : ℚ) / 161) := by
      unfold w20Cross2
      rw [show (((insert 7 ({23} : Finset ℕ))) ×ˢ ((insert 7 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = {(7, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 7 ({23} : Finset ℕ)) (w20Kappa 187 ({7} : Finset ℕ)) = ((192 : ℚ) / 161) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 7 ({23} : Finset ℕ)) 187 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 7 ({23} : Finset ℕ))) ×ˢ ((insert 7 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 7 ({23} : Finset ℕ)) (w20Kappa 209 ({7} : Finset ℕ)) = ((192 : ℚ) / 161) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 7 ({23} : Finset ℕ)) 209 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 7 ({23} : Finset ℕ))) ×ˢ ((insert 7 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 209 ≤ x.1 * x.2 ∧ x.1 < 209 ∧ x.2 < 209) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF9 : w20Fprod (insert 7 ({23} : Finset ℕ)) (w20Kappa 323 ({7} : Finset ℕ)) = ((192 : ℚ) / 161) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX9 : w20Cross2 (insert 7 ({23} : Finset ℕ)) 323 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 7 ({23} : Finset ℕ))) ×ˢ ((insert 7 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 323 ≤ x.1 * x.2 ∧ x.1 < 323 ∧ x.2 < 323) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((632 : ℚ) / 529)) + (51 : ℚ) / (146004 : ℚ) ≤
        ∑ s ∈ ({3, 11, 17, 19, 33, 51, 57, 187, 209, 323} : Finset ℕ), (s : ℚ) * (((632 : ℚ) / 529) - (w20Fprod (insert 7 ({23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8, hF9, hX9]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (C := ({7} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 7 ({23} : Finset ℕ)) (w20Kappa s ({7} : Finset ℕ)) - w20Cross2 (insert 7 ({23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 13 then 1 else if p = 23 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 13
        omega
      · show 2 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 23 ^ D'.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 13 ≤ D' := by
          have h1 := hres 13 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 23 ^ D'.factorization 23 ≤ 23 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((7742 : ℚ) / 6877) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 13 then 1 else if p = 23 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 13 ({23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 13 then 1 else if p = 23 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((7742 : ℚ) / 6877) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 146004 ≤ D := by
      have hprodle : (∏ p ∈ (insert 13 ({23} : Finset ℕ)), p ^ (fun p => if p = 13 then 1 else if p = 23 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 13 ({23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 13 ({23} : Finset ℕ)), p ^ (fun p => if p = 13 then 1 else if p = 23 then 2 else 1) p) = 6877 := by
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
    have hmissD' : ∀ r ∈ ({3, 11, 17, 19} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 11, 17, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 11, 17, 19} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 11, 17, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11, 17, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11, 17, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 13)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 11, 17, 19, 33, 51, 57, 187, 209, 323} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11, 17, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11, 17, 19} : Finset ℕ), r) = 10659 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 13 ({23} : Finset ℕ)) (w20Kappa 3 ({13} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 13 ({23} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({23} : Finset ℕ))) ×ˢ ((insert 13 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 13 ({23} : Finset ℕ)) (w20Kappa 11 ({13} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 13 ({23} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({23} : Finset ℕ))) ×ˢ ((insert 13 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 13 ({23} : Finset ℕ)) (w20Kappa 17 ({13} : Finset ℕ)) = ((14 : ℚ) / 13) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 13 ({23} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({23} : Finset ℕ))) ×ˢ ((insert 13 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 13 ({23} : Finset ℕ)) (w20Kappa 19 ({13} : Finset ℕ)) = ((14 : ℚ) / 13) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 13 ({23} : Finset ℕ)) 19 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({23} : Finset ℕ))) ×ˢ ((insert 13 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 13 ({23} : Finset ℕ)) (w20Kappa 33 ({13} : Finset ℕ)) = ((336 : ℚ) / 299) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 13 ({23} : Finset ℕ)) 33 = ((1 : ℚ) / 299) := by
      unfold w20Cross2
      rw [show (((insert 13 ({23} : Finset ℕ))) ×ˢ ((insert 13 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(13, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 13 ({23} : Finset ℕ)) (w20Kappa 51 ({13} : Finset ℕ)) = ((336 : ℚ) / 299) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 13 ({23} : Finset ℕ)) 51 = ((1 : ℚ) / 299) := by
      unfold w20Cross2
      rw [show (((insert 13 ({23} : Finset ℕ))) ×ˢ ((insert 13 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(13, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 13 ({23} : Finset ℕ)) (w20Kappa 57 ({13} : Finset ℕ)) = ((336 : ℚ) / 299) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 13 ({23} : Finset ℕ)) 57 = ((1 : ℚ) / 299) := by
      unfold w20Cross2
      rw [show (((insert 13 ({23} : Finset ℕ))) ×ˢ ((insert 13 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = {(13, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 13 ({23} : Finset ℕ)) (w20Kappa 187 ({13} : Finset ℕ)) = ((336 : ℚ) / 299) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 13 ({23} : Finset ℕ)) 187 = ((1 : ℚ) / 299) := by
      unfold w20Cross2
      rw [show (((insert 13 ({23} : Finset ℕ))) ×ˢ ((insert 13 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = {(13, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 13 ({23} : Finset ℕ)) (w20Kappa 209 ({13} : Finset ℕ)) = ((336 : ℚ) / 299) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 13 ({23} : Finset ℕ)) 209 = ((1 : ℚ) / 299) := by
      unfold w20Cross2
      rw [show (((insert 13 ({23} : Finset ℕ))) ×ˢ ((insert 13 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 209 ≤ x.1 * x.2 ∧ x.1 < 209 ∧ x.2 < 209) = {(13, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF9 : w20Fprod (insert 13 ({23} : Finset ℕ)) (w20Kappa 323 ({13} : Finset ℕ)) = ((336 : ℚ) / 299) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX9 : w20Cross2 (insert 13 ({23} : Finset ℕ)) 323 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 13 ({23} : Finset ℕ))) ×ˢ ((insert 13 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 323 ≤ x.1 * x.2 ∧ x.1 < 323 ∧ x.2 < 323) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((7742 : ℚ) / 6877)) + (51 : ℚ) / (146004 : ℚ) ≤
        ∑ s ∈ ({3, 11, 17, 19, 33, 51, 57, 187, 209, 323} : Finset ℕ), (s : ℚ) * (((7742 : ℚ) / 6877) - (w20Fprod (insert 13 ({23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8, hF9, hX9]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (C := ({13} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 13 ({23} : Finset ℕ)) (w20Kappa s ({13} : Finset ℕ)) - w20Cross2 (insert 13 ({23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 23 then 2 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 29
        omega
      · show 2 ≤ D.factorization 23
        rw [hexpD 23 (haqD 23 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 23 ^ D'.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 29 ≤ D' := by
          have h1 := hres 29 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 23 ^ D'.factorization 23 ≤ 23 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((16590 : ℚ) / 15341) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 23 then 2 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({23} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 23 then 2 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((16590 : ℚ) / 15341) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 146004 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({23} : Finset ℕ)), p ^ (fun p => if p = 23 then 2 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({23} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({23} : Finset ℕ)), p ^ (fun p => if p = 23 then 2 else if p = 29 then 1 else 1) p) = 15341 := by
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
    have hmissD' : ∀ r ∈ ({3, 11, 17, 19} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 11, 17, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 11, 17, 19} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 11, 17, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11, 17, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11, 17, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 11, 17, 19, 33, 51, 57, 187, 209, 323, 561, 627} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11, 17, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11, 17, 19} : Finset ℕ), r) = 10659 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({23} : Finset ℕ)) (w20Kappa 3 ({29} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({23} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({23} : Finset ℕ))) ×ˢ ((insert 29 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 29 ({23} : Finset ℕ)) (w20Kappa 11 ({29} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 29 ({23} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({23} : Finset ℕ))) ×ˢ ((insert 29 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 29 ({23} : Finset ℕ)) (w20Kappa 17 ({29} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 29 ({23} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({23} : Finset ℕ))) ×ˢ ((insert 29 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 29 ({23} : Finset ℕ)) (w20Kappa 19 ({29} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 29 ({23} : Finset ℕ)) 19 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({23} : Finset ℕ))) ×ˢ ((insert 29 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 29 ({23} : Finset ℕ)) (w20Kappa 33 ({29} : Finset ℕ)) = ((720 : ℚ) / 667) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 29 ({23} : Finset ℕ)) 33 = ((1 : ℚ) / 667) := by
      unfold w20Cross2
      rw [show (((insert 29 ({23} : Finset ℕ))) ×ˢ ((insert 29 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(23, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 29 ({23} : Finset ℕ)) (w20Kappa 51 ({29} : Finset ℕ)) = ((720 : ℚ) / 667) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 29 ({23} : Finset ℕ)) 51 = ((1 : ℚ) / 667) := by
      unfold w20Cross2
      rw [show (((insert 29 ({23} : Finset ℕ))) ×ˢ ((insert 29 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(23, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 29 ({23} : Finset ℕ)) (w20Kappa 57 ({29} : Finset ℕ)) = ((720 : ℚ) / 667) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 29 ({23} : Finset ℕ)) 57 = ((1 : ℚ) / 667) := by
      unfold w20Cross2
      rw [show (((insert 29 ({23} : Finset ℕ))) ×ˢ ((insert 29 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = {(23, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 29 ({23} : Finset ℕ)) (w20Kappa 187 ({29} : Finset ℕ)) = ((720 : ℚ) / 667) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 29 ({23} : Finset ℕ)) 187 = ((1 : ℚ) / 667) := by
      unfold w20Cross2
      rw [show (((insert 29 ({23} : Finset ℕ))) ×ˢ ((insert 29 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = {(23, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 29 ({23} : Finset ℕ)) (w20Kappa 209 ({29} : Finset ℕ)) = ((720 : ℚ) / 667) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 29 ({23} : Finset ℕ)) 209 = ((1 : ℚ) / 667) := by
      unfold w20Cross2
      rw [show (((insert 29 ({23} : Finset ℕ))) ×ˢ ((insert 29 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 209 ≤ x.1 * x.2 ∧ x.1 < 209 ∧ x.2 < 209) = {(23, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF9 : w20Fprod (insert 29 ({23} : Finset ℕ)) (w20Kappa 323 ({29} : Finset ℕ)) = ((720 : ℚ) / 667) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX9 : w20Cross2 (insert 29 ({23} : Finset ℕ)) 323 = ((1 : ℚ) / 667) := by
      unfold w20Cross2
      rw [show (((insert 29 ({23} : Finset ℕ))) ×ˢ ((insert 29 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 323 ≤ x.1 * x.2 ∧ x.1 < 323 ∧ x.2 < 323) = {(23, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF10 : w20Fprod (insert 29 ({23} : Finset ℕ)) (w20Kappa 561 ({29} : Finset ℕ)) = ((16590 : ℚ) / 15341) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX10 : w20Cross2 (insert 29 ({23} : Finset ℕ)) 561 = ((1 : ℚ) / 667) := by
      unfold w20Cross2
      rw [show (((insert 29 ({23} : Finset ℕ))) ×ˢ ((insert 29 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 561 ≤ x.1 * x.2 ∧ x.1 < 561 ∧ x.2 < 561) = {(23, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF11 : w20Fprod (insert 29 ({23} : Finset ℕ)) (w20Kappa 627 ({29} : Finset ℕ)) = ((16590 : ℚ) / 15341) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX11 : w20Cross2 (insert 29 ({23} : Finset ℕ)) 627 = ((1 : ℚ) / 667) := by
      unfold w20Cross2
      rw [show (((insert 29 ({23} : Finset ℕ))) ×ˢ ((insert 29 ({23} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 627 ≤ x.1 * x.2 ∧ x.1 < 627 ∧ x.2 < 627) = {(23, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((16590 : ℚ) / 15341)) + (51 : ℚ) / (146004 : ℚ) ≤
        ∑ s ∈ ({3, 11, 17, 19, 33, 51, 57, 187, 209, 323, 561, 627} : Finset ℕ), (s : ℚ) * (((16590 : ℚ) / 15341) - (w20Fprod (insert 29 ({23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({23} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8, hF9, hX9, hF10, hX10, hF11, hX11]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (C := ({29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({23} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({23} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_qd_31 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = (∅ : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  exfalso
  have hD'1 : D' = 1 := by
    by_contra hne
    obtain ⟨p, hpp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hmem : p ∈ D'.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpdvd, hD'0⟩
    rw [hSeq] at hmem
    simp at hmem
  rw [hD'1, mul_one] at hDeq
  have hqle := (w19_q_boundsB hqmem).2
  omega

end Erdos470
