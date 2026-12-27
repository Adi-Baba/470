import Erdos470.WindowGrid0
import Mathlib.Tactic

namespace Erdos470

open Finset

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000


theorem w20grid_A_3_7_13_q5 {D' : ℕ} (hD'0 : D' ≠ 0)
    (hsupp : D'.primeFactors = ({3,7,13} : Finset ℕ))
    (hE0 : (0 : ℚ) ≤ (((5 : ℕ) : ℚ) + 1) * (sigma D' : ℚ) - 2 * ((5 : ℕ) : ℚ) * (D' : ℚ))
    (hEK : (((5 : ℕ) : ℚ) + 1) * (sigma D' : ℚ) - 2 * ((5 : ℕ) : ℚ) * (D' : ℚ) ≤ (((52 : ℕ) : ℚ)))
    (hbig : 100000000 < 5 * D') : False := by
  have hSprime : ∀ p ∈ ({3,7,13} : Finset ℕ), p.Prime := by
    intro p hp
    fin_cases hp <;> norm_num
  have hlb3 : 1 ≤ D'.factorization 3 :=
    (by norm_num : Nat.Prime 3).factorization_pos_of_dvd hD'0
      (Nat.mem_primeFactors.mp (show (3 : ℕ) ∈ D'.primeFactors by rw [hsupp]; decide)).2.1
  have hu13 : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ 1 := by
    rw [div_le_one (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _)]
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have h1u3 : (0 : ℚ) ≤ 1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) := by linarith [hu13]
  have hlb7 : 1 ≤ D'.factorization 7 :=
    (by norm_num : Nat.Prime 7).factorization_pos_of_dvd hD'0
      (Nat.mem_primeFactors.mp (show (7 : ℕ) ∈ D'.primeFactors by rw [hsupp]; decide)).2.1
  have hu17 : (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) ≤ 1 := by
    rw [div_le_one (pow_pos (by exact_mod_cast (show (0 : ℕ) < 7 by norm_num)) _)]
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have h1u7 : (0 : ℚ) ≤ 1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) := by linarith [hu17]
  have hlb13 : 1 ≤ D'.factorization 13 :=
    (by norm_num : Nat.Prime 13).factorization_pos_of_dvd hD'0
      (Nat.mem_primeFactors.mp (show (13 : ℕ) ∈ D'.primeFactors by rw [hsupp]; decide)).2.1
  have hu113 : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) ≤ 1 := by
    rw [div_le_one (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _)]
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have h1u13 : (0 : ℚ) ≤ 1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) := by linarith [hu113]
  have hSinfpos : (0 : ℚ) < ∏ p ∈ ({3,7,13} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1) := by
    apply Finset.prod_pos
    intro p hp
    fin_cases hp <;> norm_num
  have hD'pos : (0 : ℚ) < (D' : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hD'0
  obtain ⟨hb1, hb2⟩ := w20g_prod_bounds hSprime hD'0 hsupp hE0 hEK
  have hexp : (∏ p ∈ ({3,7,13} : Finset ℕ), (1 - (1 : ℚ) / (p : ℚ) ^ (D'.factorization p + 1))) = ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)))) := by
    simp only [Finset.prod_insert (show (3 : ℕ) ∉ ({7,13} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({13} : Finset ℕ) by decide), Finset.prod_singleton]
  rw [hexp] at hb1 hb2
  have hDprod : (D' : ℚ) = ((((3 : ℕ) : ℚ)) ^ (D'.factorization 3) * ((((7 : ℕ) : ℚ)) ^ (D'.factorization 7) * (((13 : ℕ) : ℚ)) ^ (D'.factorization 13))) := by
    rw [w18_Mprod_of_supp hD'0 hsupp]
    simp only [Finset.prod_insert (show (3 : ℕ) ∉ ({7,13} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({13} : Finset ℕ) by decide), Finset.prod_singleton]
  by_cases hsp : D'.factorization 3 ≤ 1
  · by_cases hsp : D'.factorization 7 ≤ 1
    · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) := by
        have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
        linarith [h1d]
      have hf7 : (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) := by
        have h1d : (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) :=
          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 7 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega))
        linarith [h1d]
      have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) ≤ 1 := by
        have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) := by positivity
        linarith [hnn]
      have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) * 1)) := mul_le_mul hf3 (mul_le_mul hf7 (hf13) (h1u13) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u7 (h1u13)) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))
      have hcert : (∏ p ∈ ({3,7,13} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) * 1)) < (2 * ((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) + 1)) := by
        norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,13} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({13} : Finset ℕ) by decide), Finset.prod_singleton]
      have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
      linarith [hb1, hmul, hcert]
    · have hlb7 : 2 ≤ D'.factorization 7 := by omega
      by_cases hsp : D'.factorization 13 ≤ 1
      · by_cases hsp : D'.factorization 7 ≤ 2
        · have hDprodN : D' = ((3 : ℕ) ^ (D'.factorization 3) * ((7 : ℕ) ^ (D'.factorization 7) * (13 : ℕ) ^ (D'.factorization 13))) := by
            have h := Nat.prod_primeFactors_pow_factorization hD'0
            rw [hsupp] at h
            exact h.trans (by simp only [Finset.prod_insert (show (3 : ℕ) ∉ ({7,13} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({13} : Finset ℕ) by decide), Finset.prod_singleton])
          have hle : ((3 : ℕ) ^ (D'.factorization 3) * ((7 : ℕ) ^ (D'.factorization 7) * (13 : ℕ) ^ (D'.factorization 13))) ≤ ((3 : ℕ) ^ (1) * ((7 : ℕ) ^ (2) * (13 : ℕ) ^ (1))) := mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) (pow_le_pow_right₀ (by norm_num) (by omega)) (Nat.zero_le _) (Nat.zero_le _)) (Nat.zero_le _) (Nat.zero_le _)
          have hcert : 5 * ((3 : ℕ) ^ (1) * ((7 : ℕ) ^ (2) * (13 : ℕ) ^ (1))) ≤ 100000000 := by norm_num
          have hqle : 5 * D' ≤ 5 * ((3 : ℕ) ^ (1) * ((7 : ℕ) ^ (2) * (13 : ℕ) ^ (1))) := by
            rw [hDprodN]
            exact Nat.mul_le_mul_left _ hle
          omega
        · have hlb7 : 3 ≤ D'.factorization 7 := by omega
          have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) := by
            have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1) :=
              one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
            linarith [h1d]
          have hf7 : (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) := by
            have h1d : (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) ≤ (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1) :=
              one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 7 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega))
            linarith [h1d]
          have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) := by
            have h1d : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1) :=
              one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega))
            linarith [h1d]
          have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) * (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)))) := mul_le_mul hf3 (mul_le_mul hf7 (hf13) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)) (h1u7)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (h1u3)
          have hDge : ((13377 : ℕ) : ℚ) ≤ (D' : ℚ) := by
            rw [hDprod]
            have heq : ((13377 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (1) * ((((7 : ℕ) : ℚ)) ^ (3) * (((13 : ℕ) : ℚ)) ^ (1))) := by norm_num
            rw [heq]
            exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)
          have hKDle : (((52 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((52 : ℕ) : ℚ)) / ((13377 : ℕ) : ℚ) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
          have hcert : 2 * ((5 : ℕ) : ℚ) + (((52 : ℕ) : ℚ)) / ((13377 : ℕ) : ℚ) < (∏ p ∈ ({3,7,13} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) * (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)))) * (((5 : ℕ) : ℚ) + 1) := by
            norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,13} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({13} : Finset ℕ) by decide), Finset.prod_singleton]
          have hmulge : (∏ p ∈ ({3,7,13} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) * (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)))) * (((5 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,7,13} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)))) * (((5 : ℕ) : ℚ) + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
          linarith [hb2, hmulge, hcert, hKDle]
      · have hlb13 : 2 ≤ D'.factorization 13 := by omega
        have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) := by
          have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1) :=
            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
          linarith [h1d]
        have hf7 : (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) := by
          have h1d : (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) ≤ (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1) :=
            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 7 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega))
          linarith [h1d]
        have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) := by
          have h1d : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1) :=
            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega))
          linarith [h1d]
        have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)))) := mul_le_mul hf3 (mul_le_mul hf7 (hf13) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num)) (h1u7)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (h1u3)
        have hDge : ((24843 : ℕ) : ℚ) ≤ (D' : ℚ) := by
          rw [hDprod]
          have heq : ((24843 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (1) * ((((7 : ℕ) : ℚ)) ^ (2) * (((13 : ℕ) : ℚ)) ^ (2))) := by norm_num
          rw [heq]
          exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)
        have hKDle : (((52 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((52 : ℕ) : ℚ)) / ((24843 : ℕ) : ℚ) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
        have hcert : 2 * ((5 : ℕ) : ℚ) + (((52 : ℕ) : ℚ)) / ((24843 : ℕ) : ℚ) < (∏ p ∈ ({3,7,13} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)))) * (((5 : ℕ) : ℚ) + 1) := by
          norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,13} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({13} : Finset ℕ) by decide), Finset.prod_singleton]
        have hmulge : (∏ p ∈ ({3,7,13} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)))) * (((5 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,7,13} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)))) * (((5 : ℕ) : ℚ) + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
        linarith [hb2, hmulge, hcert, hKDle]
  · have hlb3 : 2 ≤ D'.factorization 3 := by omega
    have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) := by
      have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1) :=
        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
      linarith [h1d]
    have hf7 : (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) := by
      have h1d : (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) ≤ (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1) :=
        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 7 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega))
      linarith [h1d]
    have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) := by
      have h1d : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1) :=
        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega))
      linarith [h1d]
    have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)))) := mul_le_mul hf3 (mul_le_mul hf7 (hf13) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)) (h1u7)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (h1u3)
    have hDge : ((819 : ℕ) : ℚ) ≤ (D' : ℚ) := by
      rw [hDprod]
      have heq : ((819 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (2) * ((((7 : ℕ) : ℚ)) ^ (1) * (((13 : ℕ) : ℚ)) ^ (1))) := by norm_num
      rw [heq]
      exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)
    have hKDle : (((52 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((52 : ℕ) : ℚ)) / ((819 : ℕ) : ℚ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
    have hcert : 2 * ((5 : ℕ) : ℚ) + (((52 : ℕ) : ℚ)) / ((819 : ℕ) : ℚ) < (∏ p ∈ ({3,7,13} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)))) * (((5 : ℕ) : ℚ) + 1) := by
      norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,13} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({13} : Finset ℕ) by decide), Finset.prod_singleton]
    have hmulge : (∏ p ∈ ({3,7,13} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)))) * (((5 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,7,13} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)))) * (((5 : ℕ) : ℚ) + 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
    linarith [hb2, hmulge, hcert, hKDle]

theorem w20grid_A_3_11_13_17_q5 {D' : ℕ} (hD'0 : D' ≠ 0)
    (hsupp : D'.primeFactors = ({3,11,13,17} : Finset ℕ))
    (hE0 : (0 : ℚ) ≤ (((5 : ℕ) : ℚ) + 1) * (sigma D' : ℚ) - 2 * ((5 : ℕ) : ℚ) * (D' : ℚ))
    (hEK : (((5 : ℕ) : ℚ) + 1) * (sigma D' : ℚ) - 2 * ((5 : ℕ) : ℚ) * (D' : ℚ) ≤ (((52 : ℕ) : ℚ)))
    (hbig : 100000000 < 5 * D') : False := by
  have hSprime : ∀ p ∈ ({3,11,13,17} : Finset ℕ), p.Prime := by
    intro p hp
    fin_cases hp <;> norm_num
  have hlb3 : 1 ≤ D'.factorization 3 :=
    (by norm_num : Nat.Prime 3).factorization_pos_of_dvd hD'0
      (Nat.mem_primeFactors.mp (show (3 : ℕ) ∈ D'.primeFactors by rw [hsupp]; decide)).2.1
  have hu13 : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ 1 := by
    rw [div_le_one (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _)]
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have h1u3 : (0 : ℚ) ≤ 1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) := by linarith [hu13]
  have hlb11 : 1 ≤ D'.factorization 11 :=
    (by norm_num : Nat.Prime 11).factorization_pos_of_dvd hD'0
      (Nat.mem_primeFactors.mp (show (11 : ℕ) ∈ D'.primeFactors by rw [hsupp]; decide)).2.1
  have hu111 : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) ≤ 1 := by
    rw [div_le_one (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _)]
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have h1u11 : (0 : ℚ) ≤ 1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) := by linarith [hu111]
  have hlb13 : 1 ≤ D'.factorization 13 :=
    (by norm_num : Nat.Prime 13).factorization_pos_of_dvd hD'0
      (Nat.mem_primeFactors.mp (show (13 : ℕ) ∈ D'.primeFactors by rw [hsupp]; decide)).2.1
  have hu113 : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) ≤ 1 := by
    rw [div_le_one (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _)]
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have h1u13 : (0 : ℚ) ≤ 1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) := by linarith [hu113]
  have hlb17 : 1 ≤ D'.factorization 17 :=
    (by norm_num : Nat.Prime 17).factorization_pos_of_dvd hD'0
      (Nat.mem_primeFactors.mp (show (17 : ℕ) ∈ D'.primeFactors by rw [hsupp]; decide)).2.1
  have hu117 : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ 1 := by
    rw [div_le_one (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _)]
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have h1u17 : (0 : ℚ) ≤ 1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by linarith [hu117]
  have hSinfpos : (0 : ℚ) < ∏ p ∈ ({3,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1) := by
    apply Finset.prod_pos
    intro p hp
    fin_cases hp <;> norm_num
  have hD'pos : (0 : ℚ) < (D' : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hD'0
  obtain ⟨hb1, hb2⟩ := w20g_prod_bounds hSprime hD'0 hsupp hE0 hEK
  have hexp : (∏ p ∈ ({3,11,13,17} : Finset ℕ), (1 - (1 : ℚ) / (p : ℚ) ^ (D'.factorization p + 1))) = ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1))))) := by
    simp only [Finset.prod_insert (show (3 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
  rw [hexp] at hb1 hb2
  have hDprod : (D' : ℚ) = ((((3 : ℕ) : ℚ)) ^ (D'.factorization 3) * ((((11 : ℕ) : ℚ)) ^ (D'.factorization 11) * ((((13 : ℕ) : ℚ)) ^ (D'.factorization 13) * (((17 : ℕ) : ℚ)) ^ (D'.factorization 17)))) := by
    rw [w18_Mprod_of_supp hD'0 hsupp]
    simp only [Finset.prod_insert (show (3 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
  by_cases hsp : D'.factorization 3 ≤ 1
  · by_cases hsp : D'.factorization 11 ≤ 1
    · by_cases hsp : D'.factorization 13 ≤ 1
      · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) := by
          have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
          linarith [h1d]
        have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) := by
          have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) :=
            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
          linarith [h1d]
        have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) := by
          have h1d : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) :=
            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega))
          linarith [h1d]
        have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ 1 := by
          have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by positivity
          linarith [hnn]
        have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * 1))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) (h1u17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u13 (h1u17)) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))
        have hcert : (∏ p ∈ ({3,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * 1))) < (2 * ((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) + 1)) := by
          norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
        have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
        linarith [hb1, hmul, hcert]
      · have hlb13 : 2 ≤ D'.factorization 13 := by omega
        have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) := by
          have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1) :=
            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
          linarith [h1d]
        have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) := by
          have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1) :=
            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
          linarith [h1d]
        have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) := by
          have h1d : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1) :=
            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega))
          linarith [h1d]
        have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) := by
          have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1) :=
            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
          linarith [h1d]
        have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1))))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)) (h1u13)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (h1u11)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)))) (h1u3)
        have hDge : ((94809 : ℕ) : ℚ) ≤ (D' : ℚ) := by
          rw [hDprod]
          have heq : ((94809 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (1) * ((((11 : ℕ) : ℚ)) ^ (1) * ((((13 : ℕ) : ℚ)) ^ (2) * (((17 : ℕ) : ℚ)) ^ (1)))) := by norm_num
          rw [heq]
          exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)
        have hKDle : (((52 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((52 : ℕ) : ℚ)) / ((94809 : ℕ) : ℚ) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
        have hcert : 2 * ((5 : ℕ) : ℚ) + (((52 : ℕ) : ℚ)) / ((94809 : ℕ) : ℚ) < (∏ p ∈ ({3,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1))))) * (((5 : ℕ) : ℚ) + 1) := by
          norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
        have hmulge : (∏ p ∈ ({3,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1))))) * (((5 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1))))) * (((5 : ℕ) : ℚ) + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
        linarith [hb2, hmulge, hcert, hKDle]
    · have hlb11 : 2 ≤ D'.factorization 11 := by omega
      have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) := by
        have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1) :=
          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
        linarith [h1d]
      have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) := by
        have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1) :=
          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
        linarith [h1d]
      have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) := by
        have h1d : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1) :=
          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega))
        linarith [h1d]
      have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) := by
        have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1) :=
          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
        linarith [h1d]
      have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1))))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)) (h1u13)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (h1u11)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)))) (h1u3)
      have hDge : ((80223 : ℕ) : ℚ) ≤ (D' : ℚ) := by
        rw [hDprod]
        have heq : ((80223 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (1) * ((((11 : ℕ) : ℚ)) ^ (2) * ((((13 : ℕ) : ℚ)) ^ (1) * (((17 : ℕ) : ℚ)) ^ (1)))) := by norm_num
        rw [heq]
        exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)
      have hKDle : (((52 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((52 : ℕ) : ℚ)) / ((80223 : ℕ) : ℚ) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
      have hcert : 2 * ((5 : ℕ) : ℚ) + (((52 : ℕ) : ℚ)) / ((80223 : ℕ) : ℚ) < (∏ p ∈ ({3,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1))))) * (((5 : ℕ) : ℚ) + 1) := by
        norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
      have hmulge : (∏ p ∈ ({3,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1))))) * (((5 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1))))) * (((5 : ℕ) : ℚ) + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
      linarith [hb2, hmulge, hcert, hKDle]
  · have hlb3 : 2 ≤ D'.factorization 3 := by omega
    have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) := by
      have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1) :=
        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
      linarith [h1d]
    have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) := by
      have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1) :=
        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
      linarith [h1d]
    have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) := by
      have h1d : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1) :=
        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega))
      linarith [h1d]
    have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) := by
      have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1) :=
        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
      linarith [h1d]
    have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1))))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)) (h1u13)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (h1u11)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)))) (h1u3)
    have hDge : ((21879 : ℕ) : ℚ) ≤ (D' : ℚ) := by
      rw [hDprod]
      have heq : ((21879 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (2) * ((((11 : ℕ) : ℚ)) ^ (1) * ((((13 : ℕ) : ℚ)) ^ (1) * (((17 : ℕ) : ℚ)) ^ (1)))) := by norm_num
      rw [heq]
      exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)
    have hKDle : (((52 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((52 : ℕ) : ℚ)) / ((21879 : ℕ) : ℚ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
    have hcert : 2 * ((5 : ℕ) : ℚ) + (((52 : ℕ) : ℚ)) / ((21879 : ℕ) : ℚ) < (∏ p ∈ ({3,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1))))) * (((5 : ℕ) : ℚ) + 1) := by
      norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
    have hmulge : (∏ p ∈ ({3,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1))))) * (((5 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1))))) * (((5 : ℕ) : ℚ) + 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
    linarith [hb2, hmulge, hcert, hKDle]

theorem w20grid_A_3_7_11_13_17_q23 {D' : ℕ} (hD'0 : D' ≠ 0)
    (hsupp : D'.primeFactors = ({3,7,11,13,17} : Finset ℕ))
    (hE0 : (0 : ℚ) ≤ (((23 : ℕ) : ℚ) + 1) * (sigma D' : ℚ) - 2 * ((23 : ℕ) : ℚ) * (D' : ℚ))
    (hEK : (((23 : ℕ) : ℚ) + 1) * (sigma D' : ℚ) - 2 * ((23 : ℕ) : ℚ) * (D' : ℚ) ≤ (((52 : ℕ) : ℚ)))
    (hbig : 100000000 < 23 * D') : False := by
  have hSprime : ∀ p ∈ ({3,7,11,13,17} : Finset ℕ), p.Prime := by
    intro p hp
    fin_cases hp <;> norm_num
  have hlb3 : 1 ≤ D'.factorization 3 :=
    (by norm_num : Nat.Prime 3).factorization_pos_of_dvd hD'0
      (Nat.mem_primeFactors.mp (show (3 : ℕ) ∈ D'.primeFactors by rw [hsupp]; decide)).2.1
  have hu13 : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ 1 := by
    rw [div_le_one (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _)]
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have h1u3 : (0 : ℚ) ≤ 1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) := by linarith [hu13]
  have hlb7 : 1 ≤ D'.factorization 7 :=
    (by norm_num : Nat.Prime 7).factorization_pos_of_dvd hD'0
      (Nat.mem_primeFactors.mp (show (7 : ℕ) ∈ D'.primeFactors by rw [hsupp]; decide)).2.1
  have hu17 : (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) ≤ 1 := by
    rw [div_le_one (pow_pos (by exact_mod_cast (show (0 : ℕ) < 7 by norm_num)) _)]
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have h1u7 : (0 : ℚ) ≤ 1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) := by linarith [hu17]
  have hlb11 : 1 ≤ D'.factorization 11 :=
    (by norm_num : Nat.Prime 11).factorization_pos_of_dvd hD'0
      (Nat.mem_primeFactors.mp (show (11 : ℕ) ∈ D'.primeFactors by rw [hsupp]; decide)).2.1
  have hu111 : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) ≤ 1 := by
    rw [div_le_one (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _)]
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have h1u11 : (0 : ℚ) ≤ 1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) := by linarith [hu111]
  have hlb13 : 1 ≤ D'.factorization 13 :=
    (by norm_num : Nat.Prime 13).factorization_pos_of_dvd hD'0
      (Nat.mem_primeFactors.mp (show (13 : ℕ) ∈ D'.primeFactors by rw [hsupp]; decide)).2.1
  have hu113 : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) ≤ 1 := by
    rw [div_le_one (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _)]
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have h1u13 : (0 : ℚ) ≤ 1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) := by linarith [hu113]
  have hlb17 : 1 ≤ D'.factorization 17 :=
    (by norm_num : Nat.Prime 17).factorization_pos_of_dvd hD'0
      (Nat.mem_primeFactors.mp (show (17 : ℕ) ∈ D'.primeFactors by rw [hsupp]; decide)).2.1
  have hu117 : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ 1 := by
    rw [div_le_one (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _)]
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have h1u17 : (0 : ℚ) ≤ 1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by linarith [hu117]
  have hSinfpos : (0 : ℚ) < ∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1) := by
    apply Finset.prod_pos
    intro p hp
    fin_cases hp <;> norm_num
  have hD'pos : (0 : ℚ) < (D' : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hD'0
  obtain ⟨hb1, hb2⟩ := w20g_prod_bounds hSprime hD'0 hsupp hE0 hEK
  have hexp : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (1 - (1 : ℚ) / (p : ℚ) ^ (D'.factorization p + 1))) = ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) := by
    simp only [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
  rw [hexp] at hb1 hb2
  have hDprod : (D' : ℚ) = ((((3 : ℕ) : ℚ)) ^ (D'.factorization 3) * ((((7 : ℕ) : ℚ)) ^ (D'.factorization 7) * ((((11 : ℕ) : ℚ)) ^ (D'.factorization 11) * ((((13 : ℕ) : ℚ)) ^ (D'.factorization 13) * (((17 : ℕ) : ℚ)) ^ (D'.factorization 17))))) := by
    rw [w18_Mprod_of_supp hD'0 hsupp]
    simp only [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
  by_cases hsp : D'.factorization 3 ≤ 1
  · by_cases hsp : D'.factorization 7 ≤ 1
    · by_cases hsp : D'.factorization 11 ≤ 1
      · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) := by
          have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
          linarith [h1d]
        have hf7 : (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) := by
          have h1d : (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) :=
            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 7 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega))
          linarith [h1d]
        have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) := by
          have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) :=
            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
          linarith [h1d]
        have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) ≤ 1 := by
          have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) := by positivity
          linarith [hnn]
        have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ 1 := by
          have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by positivity
          linarith [hnn]
        have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * 1)))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) (h1u17) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u13 (h1u17)) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u7 (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))
        have hcert : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * 1)))) < (2 * ((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) + 1)) := by
          norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
        have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
        linarith [hb1, hmul, hcert]
      · have hlb11 : 2 ≤ D'.factorization 11 := by omega
        by_cases hsp : D'.factorization 13 ≤ 1
        · by_cases hsp : D'.factorization 17 ≤ 1
          · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) := by
              have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
                one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
              linarith [h1d]
            have hf7 : (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) := by
              have h1d : (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) :=
                one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 7 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega))
              linarith [h1d]
            have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ 1 := by
              have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) := by positivity
              linarith [hnn]
            have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) := by
              have h1d : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) :=
                one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega))
              linarith [h1d]
            have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) := by
              have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) :=
                one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
              linarith [h1d]
            have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) (h1u17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u13 (h1u17)) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u7 (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))
            have hcert : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) < (2 * ((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) + 1)) := by
              norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
            have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
            linarith [hb1, hmul, hcert]
          · have hlb17 : 2 ≤ D'.factorization 17 := by omega
            by_cases hsp : D'.factorization 11 ≤ 2
            · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) := by
                have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                linarith [h1d]
              have hf7 : (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) := by
                have h1d : (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 7 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega))
                linarith [h1d]
              have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) := by
                have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
                linarith [h1d]
              have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) := by
                have h1d : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega))
                linarith [h1d]
              have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ 1 := by
                have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by positivity
                linarith [hnn]
              have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * 1)))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) (h1u17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u13 (h1u17)) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u7 (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))
              have hcert : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * 1)))) < (2 * ((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) + 1)) := by
                norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
              have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
              linarith [hb1, hmul, hcert]
            · have hlb11 : 3 ≤ D'.factorization 11 := by omega
              have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) := by
                have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                linarith [h1d]
              have hf7 : (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) := by
                have h1d : (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) ≤ (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 7 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega))
                linarith [h1d]
              have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) := by
                have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
                linarith [h1d]
              have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) := by
                have h1d : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega))
                linarith [h1d]
              have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) := by
                have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
                linarith [h1d]
              have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num)) (h1u13)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (h1u11)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num)))) (h1u7)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))))) (h1u3)
              have hDge : ((105011907 : ℕ) : ℚ) ≤ (D' : ℚ) := by
                rw [hDprod]
                have heq : ((105011907 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (1) * ((((7 : ℕ) : ℚ)) ^ (1) * ((((11 : ℕ) : ℚ)) ^ (3) * ((((13 : ℕ) : ℚ)) ^ (1) * (((17 : ℕ) : ℚ)) ^ (2))))) := by norm_num
                rw [heq]
                exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity))))) (by positivity)
              have hKDle : (((52 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((52 : ℕ) : ℚ)) / ((105011907 : ℕ) : ℚ) :=
                div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
              have hcert : 2 * ((23 : ℕ) : ℚ) + (((52 : ℕ) : ℚ)) / ((105011907 : ℕ) : ℚ) < (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)))))) * (((23 : ℕ) : ℚ) + 1) := by
                norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
              have hmulge : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)))))) * (((23 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) * (((23 : ℕ) : ℚ) + 1) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
              linarith [hb2, hmulge, hcert, hKDle]
        · have hlb13 : 2 ≤ D'.factorization 13 := by omega
          have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) := by
            have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1) :=
              one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
            linarith [h1d]
          have hf7 : (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) := by
            have h1d : (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) ≤ (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1) :=
              one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 7 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega))
            linarith [h1d]
          have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) := by
            have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1) :=
              one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
            linarith [h1d]
          have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) := by
            have h1d : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1) :=
              one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega))
            linarith [h1d]
          have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) := by
            have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1) :=
              one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
            linarith [h1d]
          have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)) (h1u13)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (h1u11)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)))) (h1u7)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))))) (h1u3)
          have hDge : ((7300293 : ℕ) : ℚ) ≤ (D' : ℚ) := by
            rw [hDprod]
            have heq : ((7300293 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (1) * ((((7 : ℕ) : ℚ)) ^ (1) * ((((11 : ℕ) : ℚ)) ^ (2) * ((((13 : ℕ) : ℚ)) ^ (2) * (((17 : ℕ) : ℚ)) ^ (1))))) := by norm_num
            rw [heq]
            exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity))))) (by positivity)
          have hKDle : (((52 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((52 : ℕ) : ℚ)) / ((7300293 : ℕ) : ℚ) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
          have hcert : 2 * ((23 : ℕ) : ℚ) + (((52 : ℕ) : ℚ)) / ((7300293 : ℕ) : ℚ) < (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) * (((23 : ℕ) : ℚ) + 1) := by
            norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
          have hmulge : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) * (((23 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) * (((23 : ℕ) : ℚ) + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
          linarith [hb2, hmulge, hcert, hKDle]
    · have hlb7 : 2 ≤ D'.factorization 7 := by omega
      have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) := by
        have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1) :=
          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
        linarith [h1d]
      have hf7 : (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) := by
        have h1d : (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) ≤ (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1) :=
          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 7 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega))
        linarith [h1d]
      have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) := by
        have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1) :=
          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
        linarith [h1d]
      have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) := by
        have h1d : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1) :=
          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega))
        linarith [h1d]
      have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) := by
        have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1) :=
          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
        linarith [h1d]
      have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)) (h1u13)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (h1u11)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)))) (h1u7)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))))) (h1u3)
      have hDge : ((357357 : ℕ) : ℚ) ≤ (D' : ℚ) := by
        rw [hDprod]
        have heq : ((357357 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (1) * ((((7 : ℕ) : ℚ)) ^ (2) * ((((11 : ℕ) : ℚ)) ^ (1) * ((((13 : ℕ) : ℚ)) ^ (1) * (((17 : ℕ) : ℚ)) ^ (1))))) := by norm_num
        rw [heq]
        exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity))))) (by positivity)
      have hKDle : (((52 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((52 : ℕ) : ℚ)) / ((357357 : ℕ) : ℚ) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
      have hcert : 2 * ((23 : ℕ) : ℚ) + (((52 : ℕ) : ℚ)) / ((357357 : ℕ) : ℚ) < (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) * (((23 : ℕ) : ℚ) + 1) := by
        norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
      have hmulge : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) * (((23 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) * (((23 : ℕ) : ℚ) + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
      linarith [hb2, hmulge, hcert, hKDle]
  · have hlb3 : 2 ≤ D'.factorization 3 := by omega
    have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) := by
      have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1) :=
        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
      linarith [h1d]
    have hf7 : (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) := by
      have h1d : (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) ≤ (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1) :=
        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 7 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega))
      linarith [h1d]
    have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) := by
      have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1) :=
        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
      linarith [h1d]
    have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) := by
      have h1d : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1) :=
        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega))
      linarith [h1d]
    have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) := by
      have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1) :=
        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
      linarith [h1d]
    have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)) (h1u13)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (h1u11)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)))) (h1u7)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))))) (h1u3)
    have hDge : ((153153 : ℕ) : ℚ) ≤ (D' : ℚ) := by
      rw [hDprod]
      have heq : ((153153 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (2) * ((((7 : ℕ) : ℚ)) ^ (1) * ((((11 : ℕ) : ℚ)) ^ (1) * ((((13 : ℕ) : ℚ)) ^ (1) * (((17 : ℕ) : ℚ)) ^ (1))))) := by norm_num
      rw [heq]
      exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity))))) (by positivity)
    have hKDle : (((52 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((52 : ℕ) : ℚ)) / ((153153 : ℕ) : ℚ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
    have hcert : 2 * ((23 : ℕ) : ℚ) + (((52 : ℕ) : ℚ)) / ((153153 : ℕ) : ℚ) < (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) * (((23 : ℕ) : ℚ) + 1) := by
      norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
    have hmulge : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) * (((23 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) * (((23 : ℕ) : ℚ) + 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
    linarith [hb2, hmulge, hcert, hKDle]

theorem w20grid_A_3_7_11_13_17_q29 {D' : ℕ} (hD'0 : D' ≠ 0)
    (hsupp : D'.primeFactors = ({3,7,11,13,17} : Finset ℕ))
    (hE0 : (0 : ℚ) ≤ (((29 : ℕ) : ℚ) + 1) * (sigma D' : ℚ) - 2 * ((29 : ℕ) : ℚ) * (D' : ℚ))
    (hEK : (((29 : ℕ) : ℚ) + 1) * (sigma D' : ℚ) - 2 * ((29 : ℕ) : ℚ) * (D' : ℚ) ≤ (((52 : ℕ) : ℚ)))
    (hbig : 100000000 < 29 * D') : False := by
  have hSprime : ∀ p ∈ ({3,7,11,13,17} : Finset ℕ), p.Prime := by
    intro p hp
    fin_cases hp <;> norm_num
  have hlb3 : 1 ≤ D'.factorization 3 :=
    (by norm_num : Nat.Prime 3).factorization_pos_of_dvd hD'0
      (Nat.mem_primeFactors.mp (show (3 : ℕ) ∈ D'.primeFactors by rw [hsupp]; decide)).2.1
  have hu13 : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ 1 := by
    rw [div_le_one (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _)]
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have h1u3 : (0 : ℚ) ≤ 1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) := by linarith [hu13]
  have hlb7 : 1 ≤ D'.factorization 7 :=
    (by norm_num : Nat.Prime 7).factorization_pos_of_dvd hD'0
      (Nat.mem_primeFactors.mp (show (7 : ℕ) ∈ D'.primeFactors by rw [hsupp]; decide)).2.1
  have hu17 : (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) ≤ 1 := by
    rw [div_le_one (pow_pos (by exact_mod_cast (show (0 : ℕ) < 7 by norm_num)) _)]
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have h1u7 : (0 : ℚ) ≤ 1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) := by linarith [hu17]
  have hlb11 : 1 ≤ D'.factorization 11 :=
    (by norm_num : Nat.Prime 11).factorization_pos_of_dvd hD'0
      (Nat.mem_primeFactors.mp (show (11 : ℕ) ∈ D'.primeFactors by rw [hsupp]; decide)).2.1
  have hu111 : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) ≤ 1 := by
    rw [div_le_one (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _)]
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have h1u11 : (0 : ℚ) ≤ 1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) := by linarith [hu111]
  have hlb13 : 1 ≤ D'.factorization 13 :=
    (by norm_num : Nat.Prime 13).factorization_pos_of_dvd hD'0
      (Nat.mem_primeFactors.mp (show (13 : ℕ) ∈ D'.primeFactors by rw [hsupp]; decide)).2.1
  have hu113 : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) ≤ 1 := by
    rw [div_le_one (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _)]
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have h1u13 : (0 : ℚ) ≤ 1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) := by linarith [hu113]
  have hlb17 : 1 ≤ D'.factorization 17 :=
    (by norm_num : Nat.Prime 17).factorization_pos_of_dvd hD'0
      (Nat.mem_primeFactors.mp (show (17 : ℕ) ∈ D'.primeFactors by rw [hsupp]; decide)).2.1
  have hu117 : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ 1 := by
    rw [div_le_one (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _)]
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have h1u17 : (0 : ℚ) ≤ 1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by linarith [hu117]
  have hSinfpos : (0 : ℚ) < ∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1) := by
    apply Finset.prod_pos
    intro p hp
    fin_cases hp <;> norm_num
  have hD'pos : (0 : ℚ) < (D' : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hD'0
  obtain ⟨hb1, hb2⟩ := w20g_prod_bounds hSprime hD'0 hsupp hE0 hEK
  have hexp : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (1 - (1 : ℚ) / (p : ℚ) ^ (D'.factorization p + 1))) = ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) := by
    simp only [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
  rw [hexp] at hb1 hb2
  have hDprod : (D' : ℚ) = ((((3 : ℕ) : ℚ)) ^ (D'.factorization 3) * ((((7 : ℕ) : ℚ)) ^ (D'.factorization 7) * ((((11 : ℕ) : ℚ)) ^ (D'.factorization 11) * ((((13 : ℕ) : ℚ)) ^ (D'.factorization 13) * (((17 : ℕ) : ℚ)) ^ (D'.factorization 17))))) := by
    rw [w18_Mprod_of_supp hD'0 hsupp]
    simp only [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
  by_cases hsp : D'.factorization 3 ≤ 1
  · by_cases hsp : D'.factorization 7 ≤ 1
    · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) := by
        have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
        linarith [h1d]
      have hf7 : (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) := by
        have h1d : (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) :=
          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 7 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega))
        linarith [h1d]
      have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ 1 := by
        have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) := by positivity
        linarith [hnn]
      have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) ≤ 1 := by
        have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) := by positivity
        linarith [hnn]
      have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ 1 := by
        have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by positivity
        linarith [hnn]
      have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * (1 * 1)))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) (h1u17) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u13 (h1u17)) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u7 (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))
      have hcert : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * (1 * 1)))) < (2 * ((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) + 1)) := by
        norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
      have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
      linarith [hb1, hmul, hcert]
    · have hlb7 : 2 ≤ D'.factorization 7 := by omega
      by_cases hsp : D'.factorization 11 ≤ 1
      · by_cases hsp : D'.factorization 13 ≤ 1
        · by_cases hsp : D'.factorization 17 ≤ 1
          · by_cases hsp : D'.factorization 7 ≤ 2
            · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) := by
                have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                linarith [h1d]
              have hf7 : (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) := by
                have h1d : (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1) ≤ (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 7 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega))
                linarith [h1d]
              have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) := by
                have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
                linarith [h1d]
              have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) := by
                have h1d : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega))
                linarith [h1d]
              have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) := by
                have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
                linarith [h1d]
              have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) (h1u17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u13 (h1u17)) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (mul_nonneg h1u7 (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))
              have hcert : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) < (2 * ((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) + 1)) := by
                norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
              have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
              linarith [hb1, hmul, hcert]
            · have hlb7 : 3 ≤ D'.factorization 7 := by omega
              have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) := by
                have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                linarith [h1d]
              have hf7 : (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) := by
                have h1d : (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) ≤ (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 7 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega))
                linarith [h1d]
              have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) := by
                have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
                linarith [h1d]
              have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) := by
                have h1d : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega))
                linarith [h1d]
              have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) := by
                have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
                linarith [h1d]
              have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)) (h1u13)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (h1u11)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)))) (h1u7)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))))) (h1u3)
              have hDge : ((2501499 : ℕ) : ℚ) ≤ (D' : ℚ) := by
                rw [hDprod]
                have heq : ((2501499 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (1) * ((((7 : ℕ) : ℚ)) ^ (3) * ((((11 : ℕ) : ℚ)) ^ (1) * ((((13 : ℕ) : ℚ)) ^ (1) * (((17 : ℕ) : ℚ)) ^ (1))))) := by norm_num
                rw [heq]
                exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity))))) (by positivity)
              have hKDle : (((52 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((52 : ℕ) : ℚ)) / ((2501499 : ℕ) : ℚ) :=
                div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
              have hcert : 2 * ((29 : ℕ) : ℚ) + (((52 : ℕ) : ℚ)) / ((2501499 : ℕ) : ℚ) < (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) * (((29 : ℕ) : ℚ) + 1) := by
                norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
              have hmulge : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) * (((29 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) * (((29 : ℕ) : ℚ) + 1) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
              linarith [hb2, hmulge, hcert, hKDle]
          · have hlb17 : 2 ≤ D'.factorization 17 := by omega
            have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) := by
              have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1) :=
                one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
              linarith [h1d]
            have hf7 : (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) := by
              have h1d : (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) ≤ (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1) :=
                one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 7 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega))
              linarith [h1d]
            have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) := by
              have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1) :=
                one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
              linarith [h1d]
            have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) := by
              have h1d : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1) :=
                one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega))
              linarith [h1d]
            have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) := by
              have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1) :=
                one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
              linarith [h1d]
            have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num)) (h1u13)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (h1u11)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num)))) (h1u7)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))))) (h1u3)
            have hDge : ((6075069 : ℕ) : ℚ) ≤ (D' : ℚ) := by
              rw [hDprod]
              have heq : ((6075069 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (1) * ((((7 : ℕ) : ℚ)) ^ (2) * ((((11 : ℕ) : ℚ)) ^ (1) * ((((13 : ℕ) : ℚ)) ^ (1) * (((17 : ℕ) : ℚ)) ^ (2))))) := by norm_num
              rw [heq]
              exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity))))) (by positivity)
            have hKDle : (((52 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((52 : ℕ) : ℚ)) / ((6075069 : ℕ) : ℚ) :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
            have hcert : 2 * ((29 : ℕ) : ℚ) + (((52 : ℕ) : ℚ)) / ((6075069 : ℕ) : ℚ) < (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)))))) * (((29 : ℕ) : ℚ) + 1) := by
              norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
            have hmulge : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)))))) * (((29 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) * (((29 : ℕ) : ℚ) + 1) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
            linarith [hb2, hmulge, hcert, hKDle]
        · have hlb13 : 2 ≤ D'.factorization 13 := by omega
          have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) := by
            have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1) :=
              one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
            linarith [h1d]
          have hf7 : (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) := by
            have h1d : (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) ≤ (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1) :=
              one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 7 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega))
            linarith [h1d]
          have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) := by
            have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1) :=
              one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
            linarith [h1d]
          have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) := by
            have h1d : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1) :=
              one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega))
            linarith [h1d]
          have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) := by
            have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1) :=
              one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
            linarith [h1d]
          have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)) (h1u13)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (h1u11)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)))) (h1u7)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))))) (h1u3)
          have hDge : ((4645641 : ℕ) : ℚ) ≤ (D' : ℚ) := by
            rw [hDprod]
            have heq : ((4645641 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (1) * ((((7 : ℕ) : ℚ)) ^ (2) * ((((11 : ℕ) : ℚ)) ^ (1) * ((((13 : ℕ) : ℚ)) ^ (2) * (((17 : ℕ) : ℚ)) ^ (1))))) := by norm_num
            rw [heq]
            exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity))))) (by positivity)
          have hKDle : (((52 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((52 : ℕ) : ℚ)) / ((4645641 : ℕ) : ℚ) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
          have hcert : 2 * ((29 : ℕ) : ℚ) + (((52 : ℕ) : ℚ)) / ((4645641 : ℕ) : ℚ) < (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) * (((29 : ℕ) : ℚ) + 1) := by
            norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
          have hmulge : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) * (((29 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) * (((29 : ℕ) : ℚ) + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
          linarith [hb2, hmulge, hcert, hKDle]
      · have hlb11 : 2 ≤ D'.factorization 11 := by omega
        have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) := by
          have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1) :=
            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
          linarith [h1d]
        have hf7 : (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) := by
          have h1d : (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) ≤ (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1) :=
            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 7 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega))
          linarith [h1d]
        have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) := by
          have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1) :=
            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
          linarith [h1d]
        have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) := by
          have h1d : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1) :=
            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega))
          linarith [h1d]
        have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) := by
          have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1) :=
            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
          linarith [h1d]
        have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)) (h1u13)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (h1u11)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)))) (h1u7)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))))) (h1u3)
        have hDge : ((3930927 : ℕ) : ℚ) ≤ (D' : ℚ) := by
          rw [hDprod]
          have heq : ((3930927 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (1) * ((((7 : ℕ) : ℚ)) ^ (2) * ((((11 : ℕ) : ℚ)) ^ (2) * ((((13 : ℕ) : ℚ)) ^ (1) * (((17 : ℕ) : ℚ)) ^ (1))))) := by norm_num
          rw [heq]
          exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity))))) (by positivity)
        have hKDle : (((52 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((52 : ℕ) : ℚ)) / ((3930927 : ℕ) : ℚ) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
        have hcert : 2 * ((29 : ℕ) : ℚ) + (((52 : ℕ) : ℚ)) / ((3930927 : ℕ) : ℚ) < (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) * (((29 : ℕ) : ℚ) + 1) := by
          norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
        have hmulge : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) * (((29 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) * (((29 : ℕ) : ℚ) + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
        linarith [hb2, hmulge, hcert, hKDle]
  · have hlb3 : 2 ≤ D'.factorization 3 := by omega
    have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) := by
      have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1) :=
        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
      linarith [h1d]
    have hf7 : (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) := by
      have h1d : (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) ≤ (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1) :=
        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 7 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega))
      linarith [h1d]
    have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) := by
      have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1) :=
        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
      linarith [h1d]
    have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) := by
      have h1d : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1) :=
        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega))
      linarith [h1d]
    have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) := by
      have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1) :=
        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
      linarith [h1d]
    have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)) (h1u13)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (h1u11)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)))) (h1u7)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))))) (h1u3)
    have hDge : ((153153 : ℕ) : ℚ) ≤ (D' : ℚ) := by
      rw [hDprod]
      have heq : ((153153 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (2) * ((((7 : ℕ) : ℚ)) ^ (1) * ((((11 : ℕ) : ℚ)) ^ (1) * ((((13 : ℕ) : ℚ)) ^ (1) * (((17 : ℕ) : ℚ)) ^ (1))))) := by norm_num
      rw [heq]
      exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity))))) (by positivity)
    have hKDle : (((52 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((52 : ℕ) : ℚ)) / ((153153 : ℕ) : ℚ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
    have hcert : 2 * ((29 : ℕ) : ℚ) + (((52 : ℕ) : ℚ)) / ((153153 : ℕ) : ℚ) < (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) * (((29 : ℕ) : ℚ) + 1) := by
      norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
    have hmulge : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) * (((29 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) * (((29 : ℕ) : ℚ) + 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
    linarith [hb2, hmulge, hcert, hKDle]

theorem w20grid_A_3_7_11_13_17_q31 {D' : ℕ} (hD'0 : D' ≠ 0)
    (hsupp : D'.primeFactors = ({3,7,11,13,17} : Finset ℕ))
    (hE0 : (0 : ℚ) ≤ (((31 : ℕ) : ℚ) + 1) * (sigma D' : ℚ) - 2 * ((31 : ℕ) : ℚ) * (D' : ℚ))
    (hEK : (((31 : ℕ) : ℚ) + 1) * (sigma D' : ℚ) - 2 * ((31 : ℕ) : ℚ) * (D' : ℚ) ≤ (((52 : ℕ) : ℚ)))
    (hbig : 100000000 < 31 * D') : False := by
  have hSprime : ∀ p ∈ ({3,7,11,13,17} : Finset ℕ), p.Prime := by
    intro p hp
    fin_cases hp <;> norm_num
  have hlb3 : 1 ≤ D'.factorization 3 :=
    (by norm_num : Nat.Prime 3).factorization_pos_of_dvd hD'0
      (Nat.mem_primeFactors.mp (show (3 : ℕ) ∈ D'.primeFactors by rw [hsupp]; decide)).2.1
  have hu13 : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ 1 := by
    rw [div_le_one (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _)]
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have h1u3 : (0 : ℚ) ≤ 1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) := by linarith [hu13]
  have hlb7 : 1 ≤ D'.factorization 7 :=
    (by norm_num : Nat.Prime 7).factorization_pos_of_dvd hD'0
      (Nat.mem_primeFactors.mp (show (7 : ℕ) ∈ D'.primeFactors by rw [hsupp]; decide)).2.1
  have hu17 : (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) ≤ 1 := by
    rw [div_le_one (pow_pos (by exact_mod_cast (show (0 : ℕ) < 7 by norm_num)) _)]
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have h1u7 : (0 : ℚ) ≤ 1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) := by linarith [hu17]
  have hlb11 : 1 ≤ D'.factorization 11 :=
    (by norm_num : Nat.Prime 11).factorization_pos_of_dvd hD'0
      (Nat.mem_primeFactors.mp (show (11 : ℕ) ∈ D'.primeFactors by rw [hsupp]; decide)).2.1
  have hu111 : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) ≤ 1 := by
    rw [div_le_one (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _)]
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have h1u11 : (0 : ℚ) ≤ 1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) := by linarith [hu111]
  have hlb13 : 1 ≤ D'.factorization 13 :=
    (by norm_num : Nat.Prime 13).factorization_pos_of_dvd hD'0
      (Nat.mem_primeFactors.mp (show (13 : ℕ) ∈ D'.primeFactors by rw [hsupp]; decide)).2.1
  have hu113 : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) ≤ 1 := by
    rw [div_le_one (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _)]
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have h1u13 : (0 : ℚ) ≤ 1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) := by linarith [hu113]
  have hlb17 : 1 ≤ D'.factorization 17 :=
    (by norm_num : Nat.Prime 17).factorization_pos_of_dvd hD'0
      (Nat.mem_primeFactors.mp (show (17 : ℕ) ∈ D'.primeFactors by rw [hsupp]; decide)).2.1
  have hu117 : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ 1 := by
    rw [div_le_one (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _)]
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have h1u17 : (0 : ℚ) ≤ 1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by linarith [hu117]
  have hSinfpos : (0 : ℚ) < ∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1) := by
    apply Finset.prod_pos
    intro p hp
    fin_cases hp <;> norm_num
  have hD'pos : (0 : ℚ) < (D' : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hD'0
  obtain ⟨hb1, hb2⟩ := w20g_prod_bounds hSprime hD'0 hsupp hE0 hEK
  have hexp : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (1 - (1 : ℚ) / (p : ℚ) ^ (D'.factorization p + 1))) = ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) := by
    simp only [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
  rw [hexp] at hb1 hb2
  have hDprod : (D' : ℚ) = ((((3 : ℕ) : ℚ)) ^ (D'.factorization 3) * ((((7 : ℕ) : ℚ)) ^ (D'.factorization 7) * ((((11 : ℕ) : ℚ)) ^ (D'.factorization 11) * ((((13 : ℕ) : ℚ)) ^ (D'.factorization 13) * (((17 : ℕ) : ℚ)) ^ (D'.factorization 17))))) := by
    rw [w18_Mprod_of_supp hD'0 hsupp]
    simp only [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
  by_cases hsp : D'.factorization 3 ≤ 1
  · by_cases hsp : D'.factorization 7 ≤ 1
    · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) := by
        have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
        linarith [h1d]
      have hf7 : (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) := by
        have h1d : (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) :=
          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 7 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega))
        linarith [h1d]
      have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ 1 := by
        have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) := by positivity
        linarith [hnn]
      have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) ≤ 1 := by
        have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) := by positivity
        linarith [hnn]
      have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ 1 := by
        have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by positivity
        linarith [hnn]
      have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * (1 * 1)))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) (h1u17) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u13 (h1u17)) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u7 (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))
      have hcert : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * (1 * 1)))) < (2 * ((31 : ℕ) : ℚ) / (((31 : ℕ) : ℚ) + 1)) := by
        norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
      have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
      linarith [hb1, hmul, hcert]
    · have hlb7 : 2 ≤ D'.factorization 7 := by omega
      by_cases hsp : D'.factorization 11 ≤ 1
      · by_cases hsp : D'.factorization 13 ≤ 1
        · by_cases hsp : D'.factorization 17 ≤ 1
          · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) := by
              have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
                one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
              linarith [h1d]
            have hf7 : (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) ≤ 1 := by
              have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) := by positivity
              linarith [hnn]
            have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) := by
              have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) :=
                one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
              linarith [h1d]
            have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) := by
              have h1d : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) :=
                one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega))
              linarith [h1d]
            have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) := by
              have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) :=
                one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
              linarith [h1d]
            have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) (h1u17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u13 (h1u17)) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17))) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u7 (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))
            have hcert : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) < (2 * ((31 : ℕ) : ℚ) / (((31 : ℕ) : ℚ) + 1)) := by
              norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
            have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
            linarith [hb1, hmul, hcert]
          · have hlb17 : 2 ≤ D'.factorization 17 := by omega
            by_cases hsp : D'.factorization 7 ≤ 2
            · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) := by
                have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                linarith [h1d]
              have hf7 : (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) := by
                have h1d : (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1) ≤ (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 7 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega))
                linarith [h1d]
              have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) := by
                have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
                linarith [h1d]
              have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) := by
                have h1d : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega))
                linarith [h1d]
              have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ 1 := by
                have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by positivity
                linarith [hnn]
              have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * 1)))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) (h1u17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u13 (h1u17)) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (mul_nonneg h1u7 (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))
              have hcert : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * 1)))) < (2 * ((31 : ℕ) : ℚ) / (((31 : ℕ) : ℚ) + 1)) := by
                norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
              have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
              linarith [hb1, hmul, hcert]
            · have hlb7 : 3 ≤ D'.factorization 7 := by omega
              have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) := by
                have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                linarith [h1d]
              have hf7 : (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) := by
                have h1d : (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) ≤ (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 7 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega))
                linarith [h1d]
              have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) := by
                have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
                linarith [h1d]
              have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) := by
                have h1d : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega))
                linarith [h1d]
              have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) := by
                have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
                linarith [h1d]
              have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num)) (h1u13)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (h1u11)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num)))) (h1u7)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))))) (h1u3)
              have hDge : ((42525483 : ℕ) : ℚ) ≤ (D' : ℚ) := by
                rw [hDprod]
                have heq : ((42525483 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (1) * ((((7 : ℕ) : ℚ)) ^ (3) * ((((11 : ℕ) : ℚ)) ^ (1) * ((((13 : ℕ) : ℚ)) ^ (1) * (((17 : ℕ) : ℚ)) ^ (2))))) := by norm_num
                rw [heq]
                exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity))))) (by positivity)
              have hKDle : (((52 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((52 : ℕ) : ℚ)) / ((42525483 : ℕ) : ℚ) :=
                div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
              have hcert : 2 * ((31 : ℕ) : ℚ) + (((52 : ℕ) : ℚ)) / ((42525483 : ℕ) : ℚ) < (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)))))) * (((31 : ℕ) : ℚ) + 1) := by
                norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
              have hmulge : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)))))) * (((31 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) * (((31 : ℕ) : ℚ) + 1) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
              linarith [hb2, hmulge, hcert, hKDle]
        · have hlb13 : 2 ≤ D'.factorization 13 := by omega
          have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) := by
            have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1) :=
              one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
            linarith [h1d]
          have hf7 : (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) := by
            have h1d : (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) ≤ (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1) :=
              one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 7 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega))
            linarith [h1d]
          have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) := by
            have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1) :=
              one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
            linarith [h1d]
          have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) := by
            have h1d : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1) :=
              one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega))
            linarith [h1d]
          have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) := by
            have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1) :=
              one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
            linarith [h1d]
          have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)) (h1u13)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (h1u11)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)))) (h1u7)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))))) (h1u3)
          have hDge : ((4645641 : ℕ) : ℚ) ≤ (D' : ℚ) := by
            rw [hDprod]
            have heq : ((4645641 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (1) * ((((7 : ℕ) : ℚ)) ^ (2) * ((((11 : ℕ) : ℚ)) ^ (1) * ((((13 : ℕ) : ℚ)) ^ (2) * (((17 : ℕ) : ℚ)) ^ (1))))) := by norm_num
            rw [heq]
            exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity))))) (by positivity)
          have hKDle : (((52 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((52 : ℕ) : ℚ)) / ((4645641 : ℕ) : ℚ) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
          have hcert : 2 * ((31 : ℕ) : ℚ) + (((52 : ℕ) : ℚ)) / ((4645641 : ℕ) : ℚ) < (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) * (((31 : ℕ) : ℚ) + 1) := by
            norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
          have hmulge : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) * (((31 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) * (((31 : ℕ) : ℚ) + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
          linarith [hb2, hmulge, hcert, hKDle]
      · have hlb11 : 2 ≤ D'.factorization 11 := by omega
        have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) := by
          have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1) :=
            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
          linarith [h1d]
        have hf7 : (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) := by
          have h1d : (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) ≤ (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1) :=
            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 7 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega))
          linarith [h1d]
        have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) := by
          have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1) :=
            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
          linarith [h1d]
        have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) := by
          have h1d : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1) :=
            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega))
          linarith [h1d]
        have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) := by
          have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1) :=
            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
          linarith [h1d]
        have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)) (h1u13)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (h1u11)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)))) (h1u7)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))))) (h1u3)
        have hDge : ((3930927 : ℕ) : ℚ) ≤ (D' : ℚ) := by
          rw [hDprod]
          have heq : ((3930927 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (1) * ((((7 : ℕ) : ℚ)) ^ (2) * ((((11 : ℕ) : ℚ)) ^ (2) * ((((13 : ℕ) : ℚ)) ^ (1) * (((17 : ℕ) : ℚ)) ^ (1))))) := by norm_num
          rw [heq]
          exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity))))) (by positivity)
        have hKDle : (((52 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((52 : ℕ) : ℚ)) / ((3930927 : ℕ) : ℚ) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
        have hcert : 2 * ((31 : ℕ) : ℚ) + (((52 : ℕ) : ℚ)) / ((3930927 : ℕ) : ℚ) < (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) * (((31 : ℕ) : ℚ) + 1) := by
          norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
        have hmulge : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) * (((31 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) * (((31 : ℕ) : ℚ) + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
        linarith [hb2, hmulge, hcert, hKDle]
  · have hlb3 : 2 ≤ D'.factorization 3 := by omega
    have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) := by
      have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1) :=
        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
      linarith [h1d]
    have hf7 : (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) := by
      have h1d : (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) ≤ (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1) :=
        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 7 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega))
      linarith [h1d]
    have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) := by
      have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1) :=
        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
      linarith [h1d]
    have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) := by
      have h1d : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1) :=
        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega))
      linarith [h1d]
    have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) := by
      have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1) :=
        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
      linarith [h1d]
    have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)) (h1u13)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (h1u11)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)))) (h1u7)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))))) (h1u3)
    have hDge : ((153153 : ℕ) : ℚ) ≤ (D' : ℚ) := by
      rw [hDprod]
      have heq : ((153153 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (2) * ((((7 : ℕ) : ℚ)) ^ (1) * ((((11 : ℕ) : ℚ)) ^ (1) * ((((13 : ℕ) : ℚ)) ^ (1) * (((17 : ℕ) : ℚ)) ^ (1))))) := by norm_num
      rw [heq]
      exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity))))) (by positivity)
    have hKDle : (((52 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((52 : ℕ) : ℚ)) / ((153153 : ℕ) : ℚ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
    have hcert : 2 * ((31 : ℕ) : ℚ) + (((52 : ℕ) : ℚ)) / ((153153 : ℕ) : ℚ) < (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) * (((31 : ℕ) : ℚ) + 1) := by
      norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
    have hmulge : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) * (((31 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) * (((31 : ℕ) : ℚ) + 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
    linarith [hb2, hmulge, hcert, hKDle]

end Erdos470
