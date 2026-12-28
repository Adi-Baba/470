import Erdos470.Cores21
import Mathlib.Tactic

namespace Erdos470



open Finset

set_option maxHeartbeats 6400000 in
theorem w19_bmidA_nq_27 {a b c d q D : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hqmem : q ∈ w12QsA)
    (hDdvd : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({11} : Finset ℕ)) :
    ((53 : ℤ) + 24) ≤ slack (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) D := by
  exfalso
  have hcof1 : w8Cofactor D 11 = 1 := w20_cofactor_singleton (by omega) hSeq (by norm_num)
  have hle := hres 11 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
  rw [hcof1] at hle
  omega

set_option maxHeartbeats 6400000 in
theorem w19_bmidA_nq_28 {a b c d q D : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hqmem : q ∈ w12QsA)
    (hDdvd : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({13, 17} : Finset ℕ)) :
    ((53 : ℤ) + 24) ≤ slack (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) D := by
  have hD0 : 0 < D := by omega
  have hcopDq : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
  have hDM : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d := hcopDq.dvd_of_dvd_mul_right hDdvd
  have hsuppD0 : D.primeFactors = ({13, 17} : Finset ℕ) := hSeq
  have hqmem2 := hqmem
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 3 ≤ D.factorization 13
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 13 ^ D.factorization 13 * 17 ^ D.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 17 = 13 ^ D.factorization 13 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (13 ^ D.factorization 13 * 17 ^ D.factorization 17) = 17 ^ D.factorization 17 * (13 ^ D.factorization 13) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 17 by norm_num))
        have hresb : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 13 ^ D.factorization 13 ≤ 13 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 17
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 13 ^ D.factorization 13 * 17 ^ D.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 13 = 17 ^ D.factorization 17 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (13 ^ D.factorization 13 * 17 ^ D.factorization 17) = 13 ^ D.factorization 13 * (17 ^ D.factorization 17) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 13 by norm_num))
        have hresb : 12 * 13 ≤ w8Cofactor D 13 :=
          hres 13 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 17 ^ D.factorization 17 ≤ 17 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((42980 : ℚ) / 37349) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 13 then 3 else if p = 17 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({13, 17} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((42980 : ℚ) / 37349) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 634933 ≤ D := by
      have hprodle : (∏ p ∈ ({13, 17} : Finset ℕ), p ^ (fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({13, 17} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({13, 17} : Finset ℕ), p ^ (fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p) = 634933 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 342732 ≤ D := by
        have hED0 : w8Cofactor D 13 * 13 ^ D.factorization 13 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 13)
        have hres0 : 12 * 13 ≤ w8Cofactor D 13 :=
          hres 13 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 13 ^ 3 ≤ 13 ^ D.factorization 13 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 13 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 13) * 13 ^ 3 ≤ w8Cofactor D 13 * 13 ^ D.factorization 13 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 342732 = (12 * 13) * 13 ^ 3 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 7, 11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 7, 11} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) = 231 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({13, 17} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 7 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({13, 17} : Finset ℕ) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({13, 17} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 21 (∅ : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({13, 17} : Finset ℕ) 21 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 33 (∅ : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({13, 17} : Finset ℕ) 33 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 77 (∅ : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 ({13, 17} : Finset ℕ) 77 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 231 (∅ : Finset ℕ)) = ((3294 : ℚ) / 2873) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 ({13, 17} : Finset ℕ) 231 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 231 ≤ x.1 * x.2 ∧ x.1 < 231 ∧ x.2 < 231) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((42980 : ℚ) / 37349)) + (53 : ℚ) / (634933 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - (w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({13, 17} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({13, 17} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 53 ≤ Psi (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 5) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 19
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 3 ≤ D.factorization 13
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 13 ^ D.factorization 13 * 17 ^ D.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 17 = 13 ^ D.factorization 13 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (13 ^ D.factorization 13 * 17 ^ D.factorization 17) = 17 ^ D.factorization 17 * (13 ^ D.factorization 13) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 17 by norm_num))
        have hresb : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 13 ^ D.factorization 13 ≤ 13 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 17
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 13 ^ D.factorization 13 * 17 ^ D.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 13 = 17 ^ D.factorization 17 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (13 ^ D.factorization 13 * 17 ^ D.factorization 17) = 13 ^ D.factorization 13 * (17 ^ D.factorization 17) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 13 by norm_num))
        have hresb : 12 * 13 ≤ w8Cofactor D 13 :=
          hres 13 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 17 ^ D.factorization 17 ≤ 17 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((42980 : ℚ) / 37349) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 13 then 3 else if p = 17 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({13, 17} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((42980 : ℚ) / 37349) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 634933 ≤ D := by
      have hprodle : (∏ p ∈ ({13, 17} : Finset ℕ), p ^ (fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({13, 17} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({13, 17} : Finset ℕ), p ^ (fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p) = 634933 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 342732 ≤ D := by
        have hED0 : w8Cofactor D 13 * 13 ^ D.factorization 13 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 13)
        have hres0 : 12 * 13 ≤ w8Cofactor D 13 :=
          hres 13 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 13 ^ 3 ≤ 13 ^ D.factorization 13 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 13 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 13) * 13 ^ 3 ≤ w8Cofactor D 13 * 13 ^ D.factorization 13 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 342732 = (12 * 13) * 13 ^ 3 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 7, 11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 7, 11} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) = 231 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({13, 17} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 7 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({13, 17} : Finset ℕ) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({13, 17} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 21 (∅ : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({13, 17} : Finset ℕ) 21 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 33 (∅ : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({13, 17} : Finset ℕ) 33 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 77 (∅ : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 ({13, 17} : Finset ℕ) 77 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 231 (∅ : Finset ℕ)) = ((3294 : ℚ) / 2873) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 ({13, 17} : Finset ℕ) 231 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 231 ≤ x.1 * x.2 ∧ x.1 < 231 ∧ x.2 < 231) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((42980 : ℚ) / 37349)) + (53 : ℚ) / (634933 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - (w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({13, 17} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({13, 17} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 53 ≤ Psi (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 19) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 23
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 3 ≤ D.factorization 13
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 13 ^ D.factorization 13 * 17 ^ D.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 17 = 13 ^ D.factorization 13 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (13 ^ D.factorization 13 * 17 ^ D.factorization 17) = 17 ^ D.factorization 17 * (13 ^ D.factorization 13) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 17 by norm_num))
        have hresb : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 13 ^ D.factorization 13 ≤ 13 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 17
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 13 ^ D.factorization 13 * 17 ^ D.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 13 = 17 ^ D.factorization 17 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (13 ^ D.factorization 13 * 17 ^ D.factorization 17) = 13 ^ D.factorization 13 * (17 ^ D.factorization 17) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 13 by norm_num))
        have hresb : 12 * 13 ≤ w8Cofactor D 13 :=
          hres 13 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 17 ^ D.factorization 17 ≤ 17 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((42980 : ℚ) / 37349) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 13 then 3 else if p = 17 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({13, 17} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((42980 : ℚ) / 37349) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 634933 ≤ D := by
      have hprodle : (∏ p ∈ ({13, 17} : Finset ℕ), p ^ (fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({13, 17} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({13, 17} : Finset ℕ), p ^ (fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p) = 634933 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 342732 ≤ D := by
        have hED0 : w8Cofactor D 13 * 13 ^ D.factorization 13 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 13)
        have hres0 : 12 * 13 ≤ w8Cofactor D 13 :=
          hres 13 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 13 ^ 3 ≤ 13 ^ D.factorization 13 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 13 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 13) * 13 ^ 3 ≤ w8Cofactor D 13 * 13 ^ D.factorization 13 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 342732 = (12 * 13) * 13 ^ 3 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 7, 11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 7, 11} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) = 231 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({13, 17} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 7 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({13, 17} : Finset ℕ) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({13, 17} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 21 (∅ : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({13, 17} : Finset ℕ) 21 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 33 (∅ : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({13, 17} : Finset ℕ) 33 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 77 (∅ : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 ({13, 17} : Finset ℕ) 77 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 231 (∅ : Finset ℕ)) = ((3294 : ℚ) / 2873) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 ({13, 17} : Finset ℕ) 231 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 231 ≤ x.1 * x.2 ∧ x.1 < 231 ∧ x.2 < 231) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((42980 : ℚ) / 37349)) + (53 : ℚ) / (634933 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - (w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({13, 17} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({13, 17} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 53 ≤ Psi (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 23) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 3 ≤ D.factorization 13
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 13 ^ D.factorization 13 * 17 ^ D.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 17 = 13 ^ D.factorization 13 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (13 ^ D.factorization 13 * 17 ^ D.factorization 17) = 17 ^ D.factorization 17 * (13 ^ D.factorization 13) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 17 by norm_num))
        have hresb : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 13 ^ D.factorization 13 ≤ 13 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 17
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 13 ^ D.factorization 13 * 17 ^ D.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 13 = 17 ^ D.factorization 17 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (13 ^ D.factorization 13 * 17 ^ D.factorization 17) = 13 ^ D.factorization 13 * (17 ^ D.factorization 17) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 13 by norm_num))
        have hresb : 12 * 13 ≤ w8Cofactor D 13 :=
          hres 13 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 17 ^ D.factorization 17 ≤ 17 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((42980 : ℚ) / 37349) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 13 then 3 else if p = 17 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({13, 17} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((42980 : ℚ) / 37349) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 634933 ≤ D := by
      have hprodle : (∏ p ∈ ({13, 17} : Finset ℕ), p ^ (fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({13, 17} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({13, 17} : Finset ℕ), p ^ (fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p) = 634933 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 342732 ≤ D := by
        have hED0 : w8Cofactor D 13 * 13 ^ D.factorization 13 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 13)
        have hres0 : 12 * 13 ≤ w8Cofactor D 13 :=
          hres 13 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 13 ^ 3 ≤ 13 ^ D.factorization 13 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 13 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 13) * 13 ^ 3 ≤ w8Cofactor D 13 * 13 ^ D.factorization 13 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 342732 = (12 * 13) * 13 ^ 3 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 7, 11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 7, 11} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) = 231 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({13, 17} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 7 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({13, 17} : Finset ℕ) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({13, 17} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 21 (∅ : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({13, 17} : Finset ℕ) 21 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 33 (∅ : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({13, 17} : Finset ℕ) 33 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 77 (∅ : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 ({13, 17} : Finset ℕ) 77 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 231 (∅ : Finset ℕ)) = ((3294 : ℚ) / 2873) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 ({13, 17} : Finset ℕ) 231 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 231 ≤ x.1 * x.2 ∧ x.1 < 231 ∧ x.2 < 231) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((42980 : ℚ) / 37349)) + (53 : ℚ) / (634933 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - (w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({13, 17} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({13, 17} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 53 ≤ Psi (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 29) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 31
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 3 ≤ D.factorization 13
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 13 ^ D.factorization 13 * 17 ^ D.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 17 = 13 ^ D.factorization 13 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (13 ^ D.factorization 13 * 17 ^ D.factorization 17) = 17 ^ D.factorization 17 * (13 ^ D.factorization 13) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 17 by norm_num))
        have hresb : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 13 ^ D.factorization 13 ≤ 13 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 17
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 13 ^ D.factorization 13 * 17 ^ D.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 13 = 17 ^ D.factorization 17 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (13 ^ D.factorization 13 * 17 ^ D.factorization 17) = 13 ^ D.factorization 13 * (17 ^ D.factorization 17) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 13 by norm_num))
        have hresb : 12 * 13 ≤ w8Cofactor D 13 :=
          hres 13 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 17 ^ D.factorization 17 ≤ 17 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((42980 : ℚ) / 37349) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 13 then 3 else if p = 17 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({13, 17} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((42980 : ℚ) / 37349) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 634933 ≤ D := by
      have hprodle : (∏ p ∈ ({13, 17} : Finset ℕ), p ^ (fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({13, 17} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({13, 17} : Finset ℕ), p ^ (fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p) = 634933 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 342732 ≤ D := by
        have hED0 : w8Cofactor D 13 * 13 ^ D.factorization 13 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 13)
        have hres0 : 12 * 13 ≤ w8Cofactor D 13 :=
          hres 13 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 13 ^ 3 ≤ 13 ^ D.factorization 13 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 13 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 13) * 13 ^ 3 ≤ w8Cofactor D 13 * 13 ^ D.factorization 13 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 342732 = (12 * 13) * 13 ^ 3 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 7, 11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 7, 11} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) = 231 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({13, 17} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 7 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({13, 17} : Finset ℕ) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({13, 17} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 21 (∅ : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({13, 17} : Finset ℕ) 21 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 33 (∅ : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({13, 17} : Finset ℕ) 33 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 77 (∅ : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 ({13, 17} : Finset ℕ) 77 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 231 (∅ : Finset ℕ)) = ((3294 : ℚ) / 2873) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 ({13, 17} : Finset ℕ) 231 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 231 ≤ x.1 * x.2 ∧ x.1 < 231 ∧ x.2 < 231) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((42980 : ℚ) / 37349)) + (53 : ℚ) / (634933 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - (w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({13, 17} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({13, 17} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 53 ≤ Psi (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 31) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 37
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 3 ≤ D.factorization 13
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 13 ^ D.factorization 13 * 17 ^ D.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 17 = 13 ^ D.factorization 13 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (13 ^ D.factorization 13 * 17 ^ D.factorization 17) = 17 ^ D.factorization 17 * (13 ^ D.factorization 13) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 17 by norm_num))
        have hresb : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 13 ^ D.factorization 13 ≤ 13 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 17
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 13 ^ D.factorization 13 * 17 ^ D.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 13 = 17 ^ D.factorization 17 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (13 ^ D.factorization 13 * 17 ^ D.factorization 17) = 13 ^ D.factorization 13 * (17 ^ D.factorization 17) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 13 by norm_num))
        have hresb : 12 * 13 ≤ w8Cofactor D 13 :=
          hres 13 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 17 ^ D.factorization 17 ≤ 17 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((42980 : ℚ) / 37349) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 13 then 3 else if p = 17 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({13, 17} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((42980 : ℚ) / 37349) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 634933 ≤ D := by
      have hprodle : (∏ p ∈ ({13, 17} : Finset ℕ), p ^ (fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({13, 17} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({13, 17} : Finset ℕ), p ^ (fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p) = 634933 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 342732 ≤ D := by
        have hED0 : w8Cofactor D 13 * 13 ^ D.factorization 13 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 13)
        have hres0 : 12 * 13 ≤ w8Cofactor D 13 :=
          hres 13 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 13 ^ 3 ≤ 13 ^ D.factorization 13 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 13 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 13) * 13 ^ 3 ≤ w8Cofactor D 13 * 13 ^ D.factorization 13 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 342732 = (12 * 13) * 13 ^ 3 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 7, 11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 7, 11} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) = 231 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({13, 17} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 7 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({13, 17} : Finset ℕ) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({13, 17} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 21 (∅ : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({13, 17} : Finset ℕ) 21 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 33 (∅ : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({13, 17} : Finset ℕ) 33 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 77 (∅ : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 ({13, 17} : Finset ℕ) 77 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 231 (∅ : Finset ℕ)) = ((3294 : ℚ) / 2873) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 ({13, 17} : Finset ℕ) 231 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 231 ≤ x.1 * x.2 ∧ x.1 < 231 ∧ x.2 < 231) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((42980 : ℚ) / 37349)) + (53 : ℚ) / (634933 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - (w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({13, 17} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({13, 17} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 53 ≤ Psi (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 37) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 41
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 3 ≤ D.factorization 13
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 13 ^ D.factorization 13 * 17 ^ D.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 17 = 13 ^ D.factorization 13 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (13 ^ D.factorization 13 * 17 ^ D.factorization 17) = 17 ^ D.factorization 17 * (13 ^ D.factorization 13) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 17 by norm_num))
        have hresb : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 13 ^ D.factorization 13 ≤ 13 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 17
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 13 ^ D.factorization 13 * 17 ^ D.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 13 = 17 ^ D.factorization 17 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (13 ^ D.factorization 13 * 17 ^ D.factorization 17) = 13 ^ D.factorization 13 * (17 ^ D.factorization 17) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 13 by norm_num))
        have hresb : 12 * 13 ≤ w8Cofactor D 13 :=
          hres 13 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 17 ^ D.factorization 17 ≤ 17 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((42980 : ℚ) / 37349) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 13 then 3 else if p = 17 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({13, 17} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((42980 : ℚ) / 37349) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 634933 ≤ D := by
      have hprodle : (∏ p ∈ ({13, 17} : Finset ℕ), p ^ (fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({13, 17} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({13, 17} : Finset ℕ), p ^ (fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p) = 634933 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 342732 ≤ D := by
        have hED0 : w8Cofactor D 13 * 13 ^ D.factorization 13 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 13)
        have hres0 : 12 * 13 ≤ w8Cofactor D 13 :=
          hres 13 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 13 ^ 3 ≤ 13 ^ D.factorization 13 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 13 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 13) * 13 ^ 3 ≤ w8Cofactor D 13 * 13 ^ D.factorization 13 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 342732 = (12 * 13) * 13 ^ 3 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 7, 11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 7, 11} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) = 231 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({13, 17} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 7 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({13, 17} : Finset ℕ) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({13, 17} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 21 (∅ : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({13, 17} : Finset ℕ) 21 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 33 (∅ : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({13, 17} : Finset ℕ) 33 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 77 (∅ : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 ({13, 17} : Finset ℕ) 77 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 231 (∅ : Finset ℕ)) = ((3294 : ℚ) / 2873) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 ({13, 17} : Finset ℕ) 231 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 231 ≤ x.1 * x.2 ∧ x.1 < 231 ∧ x.2 < 231) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((42980 : ℚ) / 37349)) + (53 : ℚ) / (634933 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - (w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({13, 17} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({13, 17} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 53 ≤ Psi (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 41) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 43
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 3 ≤ D.factorization 13
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 13 ^ D.factorization 13 * 17 ^ D.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 17 = 13 ^ D.factorization 13 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (13 ^ D.factorization 13 * 17 ^ D.factorization 17) = 17 ^ D.factorization 17 * (13 ^ D.factorization 13) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 17 by norm_num))
        have hresb : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 13 ^ D.factorization 13 ≤ 13 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 17
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 13 ^ D.factorization 13 * 17 ^ D.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 13 = 17 ^ D.factorization 17 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (13 ^ D.factorization 13 * 17 ^ D.factorization 17) = 13 ^ D.factorization 13 * (17 ^ D.factorization 17) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 13 by norm_num))
        have hresb : 12 * 13 ≤ w8Cofactor D 13 :=
          hres 13 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 17 ^ D.factorization 17 ≤ 17 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((42980 : ℚ) / 37349) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 13 then 3 else if p = 17 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({13, 17} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((42980 : ℚ) / 37349) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 634933 ≤ D := by
      have hprodle : (∏ p ∈ ({13, 17} : Finset ℕ), p ^ (fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({13, 17} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({13, 17} : Finset ℕ), p ^ (fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p) = 634933 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 342732 ≤ D := by
        have hED0 : w8Cofactor D 13 * 13 ^ D.factorization 13 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 13)
        have hres0 : 12 * 13 ≤ w8Cofactor D 13 :=
          hres 13 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 13 ^ 3 ≤ 13 ^ D.factorization 13 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 13 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 13) * 13 ^ 3 ≤ w8Cofactor D 13 * 13 ^ D.factorization 13 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 342732 = (12 * 13) * 13 ^ 3 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 7, 11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 7, 11} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) = 231 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({13, 17} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 7 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({13, 17} : Finset ℕ) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({13, 17} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 21 (∅ : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({13, 17} : Finset ℕ) 21 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 33 (∅ : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({13, 17} : Finset ℕ) 33 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 77 (∅ : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 ({13, 17} : Finset ℕ) 77 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 231 (∅ : Finset ℕ)) = ((3294 : ℚ) / 2873) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 ({13, 17} : Finset ℕ) 231 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 231 ≤ x.1 * x.2 ∧ x.1 < 231 ∧ x.2 < 231) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((42980 : ℚ) / 37349)) + (53 : ℚ) / (634933 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - (w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({13, 17} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({13, 17} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 53 ≤ Psi (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 43) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 47
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 3 ≤ D.factorization 13
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 13 ^ D.factorization 13 * 17 ^ D.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 17 = 13 ^ D.factorization 13 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (13 ^ D.factorization 13 * 17 ^ D.factorization 17) = 17 ^ D.factorization 17 * (13 ^ D.factorization 13) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 17 by norm_num))
        have hresb : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 13 ^ D.factorization 13 ≤ 13 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 17
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 13 ^ D.factorization 13 * 17 ^ D.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 13 = 17 ^ D.factorization 17 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (13 ^ D.factorization 13 * 17 ^ D.factorization 17) = 13 ^ D.factorization 13 * (17 ^ D.factorization 17) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 13 by norm_num))
        have hresb : 12 * 13 ≤ w8Cofactor D 13 :=
          hres 13 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 17 ^ D.factorization 17 ≤ 17 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((42980 : ℚ) / 37349) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 13 then 3 else if p = 17 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({13, 17} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((42980 : ℚ) / 37349) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 634933 ≤ D := by
      have hprodle : (∏ p ∈ ({13, 17} : Finset ℕ), p ^ (fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({13, 17} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({13, 17} : Finset ℕ), p ^ (fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p) = 634933 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 342732 ≤ D := by
        have hED0 : w8Cofactor D 13 * 13 ^ D.factorization 13 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 13)
        have hres0 : 12 * 13 ≤ w8Cofactor D 13 :=
          hres 13 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 13 ^ 3 ≤ 13 ^ D.factorization 13 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 13 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 13) * 13 ^ 3 ≤ w8Cofactor D 13 * 13 ^ D.factorization 13 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 342732 = (12 * 13) * 13 ^ 3 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 7, 11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 7, 11} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) = 231 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({13, 17} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 7 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({13, 17} : Finset ℕ) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({13, 17} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 21 (∅ : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({13, 17} : Finset ℕ) 21 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 33 (∅ : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({13, 17} : Finset ℕ) 33 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 77 (∅ : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 ({13, 17} : Finset ℕ) 77 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 231 (∅ : Finset ℕ)) = ((3294 : ℚ) / 2873) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 ({13, 17} : Finset ℕ) 231 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 231 ≤ x.1 * x.2 ∧ x.1 < 231 ∧ x.2 < 231) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((42980 : ℚ) / 37349)) + (53 : ℚ) / (634933 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - (w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({13, 17} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({13, 17} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 53 ≤ Psi (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 47) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 53
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 3 ≤ D.factorization 13
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 13 ^ D.factorization 13 * 17 ^ D.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 17 = 13 ^ D.factorization 13 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (13 ^ D.factorization 13 * 17 ^ D.factorization 17) = 17 ^ D.factorization 17 * (13 ^ D.factorization 13) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 17 by norm_num))
        have hresb : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 13 ^ D.factorization 13 ≤ 13 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 17
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 13 ^ D.factorization 13 * 17 ^ D.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 13 = 17 ^ D.factorization 17 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (13 ^ D.factorization 13 * 17 ^ D.factorization 17) = 13 ^ D.factorization 13 * (17 ^ D.factorization 17) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 13 by norm_num))
        have hresb : 12 * 13 ≤ w8Cofactor D 13 :=
          hres 13 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 17 ^ D.factorization 17 ≤ 17 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((42980 : ℚ) / 37349) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 13 then 3 else if p = 17 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({13, 17} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((42980 : ℚ) / 37349) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 634933 ≤ D := by
      have hprodle : (∏ p ∈ ({13, 17} : Finset ℕ), p ^ (fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({13, 17} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({13, 17} : Finset ℕ), p ^ (fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p) = 634933 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 342732 ≤ D := by
        have hED0 : w8Cofactor D 13 * 13 ^ D.factorization 13 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 13)
        have hres0 : 12 * 13 ≤ w8Cofactor D 13 :=
          hres 13 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 13 ^ 3 ≤ 13 ^ D.factorization 13 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 13 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 13) * 13 ^ 3 ≤ w8Cofactor D 13 * 13 ^ D.factorization 13 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 342732 = (12 * 13) * 13 ^ 3 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 7, 11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 7, 11} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) = 231 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({13, 17} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 7 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({13, 17} : Finset ℕ) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({13, 17} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 21 (∅ : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({13, 17} : Finset ℕ) 21 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 33 (∅ : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({13, 17} : Finset ℕ) 33 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 77 (∅ : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 ({13, 17} : Finset ℕ) 77 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 231 (∅ : Finset ℕ)) = ((3294 : ℚ) / 2873) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 ({13, 17} : Finset ℕ) 231 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 231 ≤ x.1 * x.2 ∧ x.1 < 231 ∧ x.2 < 231) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((42980 : ℚ) / 37349)) + (53 : ℚ) / (634933 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - (w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({13, 17} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({13, 17} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 53 ≤ Psi (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 53) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 59
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 3 ≤ D.factorization 13
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 13 ^ D.factorization 13 * 17 ^ D.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 17 = 13 ^ D.factorization 13 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (13 ^ D.factorization 13 * 17 ^ D.factorization 17) = 17 ^ D.factorization 17 * (13 ^ D.factorization 13) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 17 by norm_num))
        have hresb : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 13 ^ D.factorization 13 ≤ 13 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 17
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 13 ^ D.factorization 13 * 17 ^ D.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 13 = 17 ^ D.factorization 17 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (13 ^ D.factorization 13 * 17 ^ D.factorization 17) = 13 ^ D.factorization 13 * (17 ^ D.factorization 17) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 13 by norm_num))
        have hresb : 12 * 13 ≤ w8Cofactor D 13 :=
          hres 13 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 17 ^ D.factorization 17 ≤ 17 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((42980 : ℚ) / 37349) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 13 then 3 else if p = 17 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({13, 17} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((42980 : ℚ) / 37349) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 634933 ≤ D := by
      have hprodle : (∏ p ∈ ({13, 17} : Finset ℕ), p ^ (fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({13, 17} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({13, 17} : Finset ℕ), p ^ (fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p) = 634933 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 342732 ≤ D := by
        have hED0 : w8Cofactor D 13 * 13 ^ D.factorization 13 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 13)
        have hres0 : 12 * 13 ≤ w8Cofactor D 13 :=
          hres 13 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 13 ^ 3 ≤ 13 ^ D.factorization 13 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 13 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 13) * 13 ^ 3 ≤ w8Cofactor D 13 * 13 ^ D.factorization 13 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 342732 = (12 * 13) * 13 ^ 3 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 7, 11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 7, 11} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) = 231 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({13, 17} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 7 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({13, 17} : Finset ℕ) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({13, 17} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 21 (∅ : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({13, 17} : Finset ℕ) 21 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 33 (∅ : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({13, 17} : Finset ℕ) 33 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 77 (∅ : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 ({13, 17} : Finset ℕ) 77 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 231 (∅ : Finset ℕ)) = ((3294 : ℚ) / 2873) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 ({13, 17} : Finset ℕ) 231 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 231 ≤ x.1 * x.2 ∧ x.1 < 231 ∧ x.2 < 231) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((42980 : ℚ) / 37349)) + (53 : ℚ) / (634933 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - (w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({13, 17} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({13, 17} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 53 ≤ Psi (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 59) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 61
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 3 ≤ D.factorization 13
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 13 ^ D.factorization 13 * 17 ^ D.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 17 = 13 ^ D.factorization 13 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (13 ^ D.factorization 13 * 17 ^ D.factorization 17) = 17 ^ D.factorization 17 * (13 ^ D.factorization 13) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 17 by norm_num))
        have hresb : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 13 ^ D.factorization 13 ≤ 13 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 17
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 13 ^ D.factorization 13 * 17 ^ D.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 13 = 17 ^ D.factorization 17 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (13 ^ D.factorization 13 * 17 ^ D.factorization 17) = 13 ^ D.factorization 13 * (17 ^ D.factorization 17) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 13 by norm_num))
        have hresb : 12 * 13 ≤ w8Cofactor D 13 :=
          hres 13 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 17 ^ D.factorization 17 ≤ 17 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((42980 : ℚ) / 37349) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 13 then 3 else if p = 17 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({13, 17} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((42980 : ℚ) / 37349) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 634933 ≤ D := by
      have hprodle : (∏ p ∈ ({13, 17} : Finset ℕ), p ^ (fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({13, 17} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({13, 17} : Finset ℕ), p ^ (fun p => if p = 13 then 3 else if p = 17 then 2 else 1) p) = 634933 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 342732 ≤ D := by
        have hED0 : w8Cofactor D 13 * 13 ^ D.factorization 13 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 13)
        have hres0 : 12 * 13 ≤ w8Cofactor D 13 :=
          hres 13 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 13 ^ 3 ≤ 13 ^ D.factorization 13 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 13 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 13) * 13 ^ 3 ≤ w8Cofactor D 13 * 13 ^ D.factorization 13 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 342732 = (12 * 13) * 13 ^ 3 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 7, 11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 7, 11} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) = 231 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({13, 17} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 7 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({13, 17} : Finset ℕ) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({13, 17} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 21 (∅ : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({13, 17} : Finset ℕ) 21 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 33 (∅ : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({13, 17} : Finset ℕ) 33 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 77 (∅ : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 ({13, 17} : Finset ℕ) 77 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod ({13, 17} : Finset ℕ) (w20Kappa 231 (∅ : Finset ℕ)) = ((3294 : ℚ) / 2873) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 ({13, 17} : Finset ℕ) 231 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({13, 17} : Finset ℕ)) ×ˢ (({13, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 231 ≤ x.1 * x.2 ∧ x.1 < 231 ∧ x.2 < 231) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((42980 : ℚ) / 37349)) + (53 : ℚ) / (634933 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - (w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({13, 17} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({13, 17} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 53 ≤ Psi (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 61) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2

set_option maxHeartbeats 6400000 in
theorem w19_bmidA_nq_29 {a b c d q D : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hqmem : q ∈ w12QsA)
    (hDdvd : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({13} : Finset ℕ)) :
    ((53 : ℤ) + 24) ≤ slack (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) D := by
  exfalso
  have hcof1 : w8Cofactor D 13 = 1 := w20_cofactor_singleton (by omega) hSeq (by norm_num)
  have hle := hres 13 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
  rw [hcof1] at hle
  omega

set_option maxHeartbeats 6400000 in
theorem w19_bmidA_nq_30 {a b c d q D : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hqmem : q ∈ w12QsA)
    (hDdvd : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({17} : Finset ℕ)) :
    ((53 : ℤ) + 24) ≤ slack (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) D := by
  exfalso
  have hcof1 : w8Cofactor D 17 = 1 := w20_cofactor_singleton (by omega) hSeq (by norm_num)
  have hle := hres 17 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
  rw [hcof1] at hle
  omega

set_option maxHeartbeats 6400000 in
theorem w19_bmidA_nq_31 {a b c d q D : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hqmem : q ∈ w12QsA)
    (hDdvd : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = (∅ : Finset ℕ)) :
    ((53 : ℤ) + 24) ≤ slack (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) D := by
  exfalso
  obtain ⟨p, hpp, hpdvd⟩ := Nat.exists_prime_and_dvd (show D ≠ 1 by omega)
  have hmem : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpdvd, by omega⟩
  rw [hSeq] at hmem
  simp at hmem

end Erdos470
