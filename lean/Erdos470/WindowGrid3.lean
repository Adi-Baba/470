import Erdos470.WindowGrid0
import Mathlib.Tactic

namespace Erdos470

open Finset

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000


theorem w20grid_A_3_7_11_13_17_q37 {D' : ℕ} (hD'0 : D' ≠ 0)
    (hsupp : D'.primeFactors = ({3,7,11,13,17} : Finset ℕ))
    (hE0 : (0 : ℚ) ≤ (((37 : ℕ) : ℚ) + 1) * (sigma D' : ℚ) - 2 * ((37 : ℕ) : ℚ) * (D' : ℚ))
    (hEK : (((37 : ℕ) : ℚ) + 1) * (sigma D' : ℚ) - 2 * ((37 : ℕ) : ℚ) * (D' : ℚ) ≤ (((52 : ℕ) : ℚ)))
    (hbig : 100000000 < 37 * D') : False := by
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
      have hcert : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * (1 * 1)))) < (2 * ((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) + 1)) := by
        norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
      have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
      linarith [hb1, hmul, hcert]
    · have hlb7 : 2 ≤ D'.factorization 7 := by omega
      by_cases hsp : D'.factorization 11 ≤ 1
      · by_cases hsp : D'.factorization 13 ≤ 1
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
          have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ 1 := by
            have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by positivity
            linarith [hnn]
          have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * 1)))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) (h1u17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u13 (h1u17)) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17))) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u7 (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))
          have hcert : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * 1)))) < (2 * ((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) + 1)) := by
            norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
          have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
          linarith [hb1, hmul, hcert]
        · have hlb13 : 2 ≤ D'.factorization 13 := by omega
          by_cases hsp : D'.factorization 17 ≤ 1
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
            have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) ≤ 1 := by
              have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) := by positivity
              linarith [hnn]
            have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) := by
              have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) :=
                one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
              linarith [h1d]
            have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) (h1u17) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u13 (h1u17)) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17))) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u7 (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))
            have hcert : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) < (2 * ((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) + 1)) := by
              norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
            have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
            linarith [hb1, hmul, hcert]
          · have hlb17 : 2 ≤ D'.factorization 17 := by omega
            by_cases hsp : D'.factorization 7 ≤ 2
            · by_cases hsp : D'.factorization 13 ≤ 2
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
                have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) := by
                  have h1d : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) :=
                    one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega))
                  linarith [h1d]
                have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ 1 := by
                  have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by positivity
                  linarith [hnn]
                have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * 1)))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) (h1u17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (mul_nonneg h1u13 (h1u17)) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (mul_nonneg h1u7 (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))
                have hcert : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * 1)))) < (2 * ((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) + 1)) := by
                  norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
                have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
                linarith [hb1, hmul, hcert]
              · have hlb13 : 3 ≤ D'.factorization 13 := by omega
                by_cases hsp : D'.factorization 17 ≤ 2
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
                  have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) ≤ 1 := by
                    have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) := by positivity
                    linarith [hnn]
                  have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) := by
                    have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) :=
                      one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
                    linarith [h1d]
                  have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) (h1u17) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u13 (h1u17)) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (mul_nonneg h1u7 (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))
                  have hcert : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)))))) < (2 * ((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) + 1)) := by
                    norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
                  have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
                  linarith [hb1, hmul, hcert]
                · have hlb17 : 3 ≤ D'.factorization 17 := by omega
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
                  have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (3 + 1)) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) := by
                    have h1d : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (3 + 1) :=
                      one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega))
                    linarith [h1d]
                  have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) := by
                    have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1) :=
                      one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
                    linarith [h1d]
                  have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (3 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num)) (h1u13)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num))) (h1u11)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num)))) (h1u7)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num))))) (h1u3)
                  have hDge : ((17453673237 : ℕ) : ℚ) ≤ (D' : ℚ) := by
                    rw [hDprod]
                    have heq : ((17453673237 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (1) * ((((7 : ℕ) : ℚ)) ^ (2) * ((((11 : ℕ) : ℚ)) ^ (1) * ((((13 : ℕ) : ℚ)) ^ (3) * (((17 : ℕ) : ℚ)) ^ (3))))) := by norm_num
                    rw [heq]
                    exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity))))) (by positivity)
                  have hKDle : (((52 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((52 : ℕ) : ℚ)) / ((17453673237 : ℕ) : ℚ) :=
                    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
                  have hcert : 2 * ((37 : ℕ) : ℚ) + (((52 : ℕ) : ℚ)) / ((17453673237 : ℕ) : ℚ) < (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (3 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1)))))) * (((37 : ℕ) : ℚ) + 1) := by
                    norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
                  have hmulge : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (3 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1)))))) * (((37 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) * (((37 : ℕ) : ℚ) + 1) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
                  linarith [hb2, hmulge, hcert, hKDle]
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
              have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) := by
                have h1d : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega))
                linarith [h1d]
              have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) := by
                have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
                linarith [h1d]
              have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num)) (h1u13)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (h1u11)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num)))) (h1u7)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))))) (h1u3)
              have hDge : ((552831279 : ℕ) : ℚ) ≤ (D' : ℚ) := by
                rw [hDprod]
                have heq : ((552831279 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (1) * ((((7 : ℕ) : ℚ)) ^ (3) * ((((11 : ℕ) : ℚ)) ^ (1) * ((((13 : ℕ) : ℚ)) ^ (2) * (((17 : ℕ) : ℚ)) ^ (2))))) := by norm_num
                rw [heq]
                exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity))))) (by positivity)
              have hKDle : (((52 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((52 : ℕ) : ℚ)) / ((552831279 : ℕ) : ℚ) :=
                div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
              have hcert : 2 * ((37 : ℕ) : ℚ) + (((52 : ℕ) : ℚ)) / ((552831279 : ℕ) : ℚ) < (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)))))) * (((37 : ℕ) : ℚ) + 1) := by
                norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
              have hmulge : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)))))) * (((37 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) * (((37 : ℕ) : ℚ) + 1) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
              linarith [hb2, hmulge, hcert, hKDle]
      · have hlb11 : 2 ≤ D'.factorization 11 := by omega
        by_cases hsp : D'.factorization 13 ≤ 1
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
              have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * (1 * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) (h1u17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u13 (h1u17)) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (mul_nonneg h1u7 (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))
              have hcert : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * (1 * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) < (2 * ((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) + 1)) := by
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
              have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)) (h1u13)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (h1u11)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)))) (h1u7)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))))) (h1u3)
              have hDge : ((27516489 : ℕ) : ℚ) ≤ (D' : ℚ) := by
                rw [hDprod]
                have heq : ((27516489 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (1) * ((((7 : ℕ) : ℚ)) ^ (3) * ((((11 : ℕ) : ℚ)) ^ (2) * ((((13 : ℕ) : ℚ)) ^ (1) * (((17 : ℕ) : ℚ)) ^ (1))))) := by norm_num
                rw [heq]
                exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity))))) (by positivity)
              have hKDle : (((52 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((52 : ℕ) : ℚ)) / ((27516489 : ℕ) : ℚ) :=
                div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
              have hcert : 2 * ((37 : ℕ) : ℚ) + (((52 : ℕ) : ℚ)) / ((27516489 : ℕ) : ℚ) < (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) * (((37 : ℕ) : ℚ) + 1) := by
                norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
              have hmulge : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) * (((37 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) * (((37 : ℕ) : ℚ) + 1) :=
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
            have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) := by
              have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1) :=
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
            have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num)) (h1u13)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (h1u11)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num)))) (h1u7)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))))) (h1u3)
            have hDge : ((66825759 : ℕ) : ℚ) ≤ (D' : ℚ) := by
              rw [hDprod]
              have heq : ((66825759 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (1) * ((((7 : ℕ) : ℚ)) ^ (2) * ((((11 : ℕ) : ℚ)) ^ (2) * ((((13 : ℕ) : ℚ)) ^ (1) * (((17 : ℕ) : ℚ)) ^ (2))))) := by norm_num
              rw [heq]
              exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity))))) (by positivity)
            have hKDle : (((52 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((52 : ℕ) : ℚ)) / ((66825759 : ℕ) : ℚ) :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
            have hcert : 2 * ((37 : ℕ) : ℚ) + (((52 : ℕ) : ℚ)) / ((66825759 : ℕ) : ℚ) < (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)))))) * (((37 : ℕ) : ℚ) + 1) := by
              norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
            have hmulge : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)))))) * (((37 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) * (((37 : ℕ) : ℚ) + 1) :=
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
          have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)) (h1u13)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (h1u11)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)))) (h1u7)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))))) (h1u3)
          have hDge : ((51102051 : ℕ) : ℚ) ≤ (D' : ℚ) := by
            rw [hDprod]
            have heq : ((51102051 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (1) * ((((7 : ℕ) : ℚ)) ^ (2) * ((((11 : ℕ) : ℚ)) ^ (2) * ((((13 : ℕ) : ℚ)) ^ (2) * (((17 : ℕ) : ℚ)) ^ (1))))) := by norm_num
            rw [heq]
            exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity))))) (by positivity)
          have hKDle : (((52 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((52 : ℕ) : ℚ)) / ((51102051 : ℕ) : ℚ) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
          have hcert : 2 * ((37 : ℕ) : ℚ) + (((52 : ℕ) : ℚ)) / ((51102051 : ℕ) : ℚ) < (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) * (((37 : ℕ) : ℚ) + 1) := by
            norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
          have hmulge : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) * (((37 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) * (((37 : ℕ) : ℚ) + 1) :=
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
    have hcert : 2 * ((37 : ℕ) : ℚ) + (((52 : ℕ) : ℚ)) / ((153153 : ℕ) : ℚ) < (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) * (((37 : ℕ) : ℚ) + 1) := by
      norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
    have hmulge : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) * (((37 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) * (((37 : ℕ) : ℚ) + 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
    linarith [hb2, hmulge, hcert, hKDle]

theorem w20grid_A_3_7_11_13_17_q41 {D' : ℕ} (hD'0 : D' ≠ 0)
    (hsupp : D'.primeFactors = ({3,7,11,13,17} : Finset ℕ))
    (hE0 : (0 : ℚ) ≤ (((41 : ℕ) : ℚ) + 1) * (sigma D' : ℚ) - 2 * ((41 : ℕ) : ℚ) * (D' : ℚ))
    (hEK : (((41 : ℕ) : ℚ) + 1) * (sigma D' : ℚ) - 2 * ((41 : ℕ) : ℚ) * (D' : ℚ) ≤ (((52 : ℕ) : ℚ)))
    (hbig : 100000000 < 41 * D') : False := by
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
      have hcert : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * (1 * 1)))) < (2 * ((41 : ℕ) : ℚ) / (((41 : ℕ) : ℚ) + 1)) := by
        norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
      have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
      linarith [hb1, hmul, hcert]
    · have hlb7 : 2 ≤ D'.factorization 7 := by omega
      by_cases hsp : D'.factorization 11 ≤ 1
      · by_cases hsp : D'.factorization 13 ≤ 1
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
          have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ 1 := by
            have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by positivity
            linarith [hnn]
          have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * 1)))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) (h1u17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u13 (h1u17)) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17))) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u7 (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))
          have hcert : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * 1)))) < (2 * ((41 : ℕ) : ℚ) / (((41 : ℕ) : ℚ) + 1)) := by
            norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
          have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
          linarith [hb1, hmul, hcert]
        · have hlb13 : 2 ≤ D'.factorization 13 := by omega
          by_cases hsp : D'.factorization 17 ≤ 1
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
            have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) ≤ 1 := by
              have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) := by positivity
              linarith [hnn]
            have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) := by
              have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) :=
                one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
              linarith [h1d]
            have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) (h1u17) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u13 (h1u17)) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17))) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u7 (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))
            have hcert : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) < (2 * ((41 : ℕ) : ℚ) / (((41 : ℕ) : ℚ) + 1)) := by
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
              have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) ≤ 1 := by
                have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) := by positivity
                linarith [hnn]
              have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ 1 := by
                have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by positivity
                linarith [hnn]
              have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * 1)))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) (h1u17) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u13 (h1u17)) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (mul_nonneg h1u7 (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))
              have hcert : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * 1)))) < (2 * ((41 : ℕ) : ℚ) / (((41 : ℕ) : ℚ) + 1)) := by
                norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
              have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
              linarith [hb1, hmul, hcert]
            · have hlb7 : 3 ≤ D'.factorization 7 := by omega
              by_cases hsp : D'.factorization 13 ≤ 2
              · by_cases hsp : D'.factorization 7 ≤ 3
                · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) := by
                    have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
                      one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                    linarith [h1d]
                  have hf7 : (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) := by
                    have h1d : (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1) ≤ (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) :=
                      one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 7 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega))
                    linarith [h1d]
                  have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) := by
                    have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) :=
                      one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
                    linarith [h1d]
                  have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) := by
                    have h1d : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) :=
                      one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega))
                    linarith [h1d]
                  have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ 1 := by
                    have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by positivity
                    linarith [hnn]
                  have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * 1)))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) (h1u17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (mul_nonneg h1u13 (h1u17)) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num))) (mul_nonneg h1u7 (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))
                  have hcert : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * 1)))) < (2 * ((41 : ℕ) : ℚ) / (((41 : ℕ) : ℚ) + 1)) := by
                    norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
                  have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
                  linarith [hb1, hmul, hcert]
                · have hlb7 : 4 ≤ D'.factorization 7 := by omega
                  by_cases hsp : D'.factorization 17 ≤ 2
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
                    have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) := by
                      have h1d : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) :=
                        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega))
                      linarith [h1d]
                    have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) := by
                      have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) :=
                        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
                      linarith [h1d]
                    have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) (h1u17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (mul_nonneg h1u13 (h1u17)) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17))) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u7 (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))
                    have hcert : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)))))) < (2 * ((41 : ℕ) : ℚ) / (((41 : ℕ) : ℚ) + 1)) := by
                      norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
                    have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
                    linarith [hb1, hmul, hcert]
                  · have hlb17 : 3 ≤ D'.factorization 17 := by omega
                    by_cases hsp : D'.factorization 7 ≤ 4
                    · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) := by
                        have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
                          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                        linarith [h1d]
                      have hf7 : (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (4 + 1)) := by
                        have h1d : (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (4 + 1) ≤ (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) :=
                          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 7 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega))
                        linarith [h1d]
                      have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) := by
                        have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) :=
                          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
                        linarith [h1d]
                      have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) := by
                        have h1d : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) :=
                          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega))
                        linarith [h1d]
                      have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ 1 := by
                        have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by positivity
                        linarith [hnn]
                      have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (4 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * 1)))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) (h1u17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (mul_nonneg h1u13 (h1u17)) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (4 + 1)) by norm_num))) (mul_nonneg h1u7 (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))
                      have hcert : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (4 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * 1)))) < (2 * ((41 : ℕ) : ℚ) / (((41 : ℕ) : ℚ) + 1)) := by
                        norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
                      have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
                      linarith [hb1, hmul, hcert]
                    · have hlb7 : 5 ≤ D'.factorization 7 := by omega
                      by_cases hsp : D'.factorization 17 ≤ 3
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
                        have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) := by
                          have h1d : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) :=
                            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega))
                          linarith [h1d]
                        have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1)) := by
                          have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) :=
                            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
                          linarith [h1d]
                        have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) (h1u17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (mul_nonneg h1u13 (h1u17)) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17))) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u7 (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))
                        have hcert : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1)))))) < (2 * ((41 : ℕ) : ℚ) / (((41 : ℕ) : ℚ) + 1)) := by
                          norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
                        have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
                        linarith [hb1, hmul, hcert]
                      · have hlb17 : 4 ≤ D'.factorization 17 := by omega
                        by_cases hsp : D'.factorization 7 ≤ 5
                        · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) := by
                            have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
                              one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                            linarith [h1d]
                          have hf7 : (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (5 + 1)) := by
                            have h1d : (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (5 + 1) ≤ (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) :=
                              one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 7 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega))
                            linarith [h1d]
                          have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) := by
                            have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) :=
                              one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
                            linarith [h1d]
                          have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) := by
                            have h1d : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) :=
                              one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega))
                            linarith [h1d]
                          have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ 1 := by
                            have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by positivity
                            linarith [hnn]
                          have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (5 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * 1)))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) (h1u17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (mul_nonneg h1u13 (h1u17)) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (5 + 1)) by norm_num))) (mul_nonneg h1u7 (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))
                          have hcert : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (5 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * 1)))) < (2 * ((41 : ℕ) : ℚ) / (((41 : ℕ) : ℚ) + 1)) := by
                            norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
                          have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
                          linarith [hb1, hmul, hcert]
                        · have hlb7 : 6 ≤ D'.factorization 7 := by omega
                          have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) := by
                            have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1) :=
                              one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                            linarith [h1d]
                          have hf7 : (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (6 + 1)) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) := by
                            have h1d : (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) ≤ (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (6 + 1) :=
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
                          have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (4 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) := by
                            have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (4 + 1) :=
                              one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
                            linarith [h1d]
                          have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (6 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (4 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (4 + 1)) by norm_num)) (h1u13)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (4 + 1)) by norm_num))) (h1u11)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (4 + 1)) by norm_num)))) (h1u7)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (6 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (4 + 1)) by norm_num))))) (h1u3)
                          have hDge : ((54800506193433 : ℕ) : ℚ) ≤ (D' : ℚ) := by
                            rw [hDprod]
                            have heq : ((54800506193433 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (1) * ((((7 : ℕ) : ℚ)) ^ (6) * ((((11 : ℕ) : ℚ)) ^ (1) * ((((13 : ℕ) : ℚ)) ^ (2) * (((17 : ℕ) : ℚ)) ^ (4))))) := by norm_num
                            rw [heq]
                            exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity))))) (by positivity)
                          have hKDle : (((52 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((52 : ℕ) : ℚ)) / ((54800506193433 : ℕ) : ℚ) :=
                            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
                          have hcert : 2 * ((41 : ℕ) : ℚ) + (((52 : ℕ) : ℚ)) / ((54800506193433 : ℕ) : ℚ) < (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (6 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (4 + 1)))))) * (((41 : ℕ) : ℚ) + 1) := by
                            norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
                          have hmulge : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (6 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (4 + 1)))))) * (((41 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) * (((41 : ℕ) : ℚ) + 1) :=
                            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
                          linarith [hb2, hmulge, hcert, hKDle]
              · have hlb13 : 3 ≤ D'.factorization 13 := by omega
                by_cases hsp : D'.factorization 7 ≤ 3
                · by_cases hsp : D'.factorization 17 ≤ 2
                  · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) := by
                      have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
                        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                      linarith [h1d]
                    have hf7 : (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) := by
                      have h1d : (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1) ≤ (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) :=
                        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 7 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega))
                      linarith [h1d]
                    have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) := by
                      have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) :=
                        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
                      linarith [h1d]
                    have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) ≤ 1 := by
                      have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) := by positivity
                      linarith [hnn]
                    have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) := by
                      have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) :=
                        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
                      linarith [h1d]
                    have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) (h1u17) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u13 (h1u17)) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num))) (mul_nonneg h1u7 (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))
                    have hcert : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)))))) < (2 * ((41 : ℕ) : ℚ) / (((41 : ℕ) : ℚ) + 1)) := by
                      norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
                    have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
                    linarith [hb1, hmul, hcert]
                  · have hlb17 : 3 ≤ D'.factorization 17 := by omega
                    by_cases hsp : D'.factorization 13 ≤ 3
                    · by_cases hsp : D'.factorization 17 ≤ 3
                      · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) := by
                          have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
                            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                          linarith [h1d]
                        have hf7 : (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) := by
                          have h1d : (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1) ≤ (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) :=
                            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 7 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega))
                          linarith [h1d]
                        have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) := by
                          have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) :=
                            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
                          linarith [h1d]
                        have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (3 + 1)) := by
                          have h1d : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (3 + 1) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) :=
                            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega))
                          linarith [h1d]
                        have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1)) := by
                          have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) :=
                            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
                          linarith [h1d]
                        have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (3 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) (h1u17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num))) (mul_nonneg h1u13 (h1u17)) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num))) (mul_nonneg h1u7 (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))
                        have hcert : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (3 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1)))))) < (2 * ((41 : ℕ) : ℚ) / (((41 : ℕ) : ℚ) + 1)) := by
                          norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
                        have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
                        linarith [hb1, hmul, hcert]
                      · have hlb17 : 4 ≤ D'.factorization 17 := by omega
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
                        have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (3 + 1)) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) := by
                          have h1d : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (3 + 1) :=
                            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega))
                          linarith [h1d]
                        have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (4 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) := by
                          have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (4 + 1) :=
                            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
                          linarith [h1d]
                        have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (3 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (4 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (4 + 1)) by norm_num)) (h1u13)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (4 + 1)) by norm_num))) (h1u11)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (4 + 1)) by norm_num)))) (h1u7)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (4 + 1)) by norm_num))))) (h1u3)
                        have hDge : ((2076987115203 : ℕ) : ℚ) ≤ (D' : ℚ) := by
                          rw [hDprod]
                          have heq : ((2076987115203 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (1) * ((((7 : ℕ) : ℚ)) ^ (3) * ((((11 : ℕ) : ℚ)) ^ (1) * ((((13 : ℕ) : ℚ)) ^ (3) * (((17 : ℕ) : ℚ)) ^ (4))))) := by norm_num
                          rw [heq]
                          exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity))))) (by positivity)
                        have hKDle : (((52 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((52 : ℕ) : ℚ)) / ((2076987115203 : ℕ) : ℚ) :=
                          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
                        have hcert : 2 * ((41 : ℕ) : ℚ) + (((52 : ℕ) : ℚ)) / ((2076987115203 : ℕ) : ℚ) < (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (3 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (4 + 1)))))) * (((41 : ℕ) : ℚ) + 1) := by
                          norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
                        have hmulge : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (3 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (4 + 1)))))) * (((41 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) * (((41 : ℕ) : ℚ) + 1) :=
                          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
                        linarith [hb2, hmulge, hcert, hKDle]
                    · have hlb13 : 4 ≤ D'.factorization 13 := by omega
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
                      have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (4 + 1)) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) := by
                        have h1d : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (4 + 1) :=
                          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega))
                        linarith [h1d]
                      have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) := by
                        have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1) :=
                          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
                        linarith [h1d]
                      have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (4 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num)) (h1u13)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (4 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num))) (h1u11)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (4 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num)))) (h1u7)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (4 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num))))) (h1u3)
                      have hDge : ((1588284264567 : ℕ) : ℚ) ≤ (D' : ℚ) := by
                        rw [hDprod]
                        have heq : ((1588284264567 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (1) * ((((7 : ℕ) : ℚ)) ^ (3) * ((((11 : ℕ) : ℚ)) ^ (1) * ((((13 : ℕ) : ℚ)) ^ (4) * (((17 : ℕ) : ℚ)) ^ (3))))) := by norm_num
                        rw [heq]
                        exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity))))) (by positivity)
                      have hKDle : (((52 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((52 : ℕ) : ℚ)) / ((1588284264567 : ℕ) : ℚ) :=
                        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
                      have hcert : 2 * ((41 : ℕ) : ℚ) + (((52 : ℕ) : ℚ)) / ((1588284264567 : ℕ) : ℚ) < (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (4 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1)))))) * (((41 : ℕ) : ℚ) + 1) := by
                        norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
                      have hmulge : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (4 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1)))))) * (((41 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) * (((41 : ℕ) : ℚ) + 1) :=
                        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
                      linarith [hb2, hmulge, hcert, hKDle]
                · have hlb7 : 4 ≤ D'.factorization 7 := by omega
                  have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) := by
                    have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1) :=
                      one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                    linarith [h1d]
                  have hf7 : (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (4 + 1)) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) := by
                    have h1d : (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) ≤ (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (4 + 1) :=
                      one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 7 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega))
                    linarith [h1d]
                  have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) := by
                    have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1) :=
                      one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
                    linarith [h1d]
                  have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (3 + 1)) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) := by
                    have h1d : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (3 + 1) :=
                      one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega))
                    linarith [h1d]
                  have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) := by
                    have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1) :=
                      one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
                    linarith [h1d]
                  have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (4 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (3 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num)) (h1u13)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (h1u11)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num)))) (h1u7)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (4 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))))) (h1u3)
                  have hDge : ((50307646389 : ℕ) : ℚ) ≤ (D' : ℚ) := by
                    rw [hDprod]
                    have heq : ((50307646389 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (1) * ((((7 : ℕ) : ℚ)) ^ (4) * ((((11 : ℕ) : ℚ)) ^ (1) * ((((13 : ℕ) : ℚ)) ^ (3) * (((17 : ℕ) : ℚ)) ^ (2))))) := by norm_num
                    rw [heq]
                    exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity))))) (by positivity)
                  have hKDle : (((52 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((52 : ℕ) : ℚ)) / ((50307646389 : ℕ) : ℚ) :=
                    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
                  have hcert : 2 * ((41 : ℕ) : ℚ) + (((52 : ℕ) : ℚ)) / ((50307646389 : ℕ) : ℚ) < (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (4 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (3 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)))))) * (((41 : ℕ) : ℚ) + 1) := by
                    norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
                  have hmulge : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (4 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (3 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)))))) * (((41 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) * (((41 : ℕ) : ℚ) + 1) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
                  linarith [hb2, hmulge, hcert, hKDle]
      · have hlb11 : 2 ≤ D'.factorization 11 := by omega
        by_cases hsp : D'.factorization 13 ≤ 1
        · by_cases hsp : D'.factorization 17 ≤ 1
          · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) := by
              have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
                one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
              linarith [h1d]
            have hf7 : (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) ≤ 1 := by
              have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) := by positivity
              linarith [hnn]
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
            have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * (1 * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) (h1u17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u13 (h1u17)) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17))) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u7 (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))
            have hcert : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * (1 * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) < (2 * ((41 : ℕ) : ℚ) / (((41 : ℕ) : ℚ) + 1)) := by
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
              have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ 1 := by
                have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) := by positivity
                linarith [hnn]
              have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) := by
                have h1d : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega))
                linarith [h1d]
              have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ 1 := by
                have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by positivity
                linarith [hnn]
              have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * (1 * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * 1)))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) (h1u17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u13 (h1u17)) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (mul_nonneg h1u7 (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))
              have hcert : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * (1 * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * 1)))) < (2 * ((41 : ℕ) : ℚ) / (((41 : ℕ) : ℚ) + 1)) := by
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
              have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) := by
                have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1) :=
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
              have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num)) (h1u13)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (h1u11)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num)))) (h1u7)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))))) (h1u3)
              have hDge : ((467780313 : ℕ) : ℚ) ≤ (D' : ℚ) := by
                rw [hDprod]
                have heq : ((467780313 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (1) * ((((7 : ℕ) : ℚ)) ^ (3) * ((((11 : ℕ) : ℚ)) ^ (2) * ((((13 : ℕ) : ℚ)) ^ (1) * (((17 : ℕ) : ℚ)) ^ (2))))) := by norm_num
                rw [heq]
                exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity))))) (by positivity)
              have hKDle : (((52 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((52 : ℕ) : ℚ)) / ((467780313 : ℕ) : ℚ) :=
                div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
              have hcert : 2 * ((41 : ℕ) : ℚ) + (((52 : ℕ) : ℚ)) / ((467780313 : ℕ) : ℚ) < (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)))))) * (((41 : ℕ) : ℚ) + 1) := by
                norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
              have hmulge : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)))))) * (((41 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) * (((41 : ℕ) : ℚ) + 1) :=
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
          have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)) (h1u13)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (h1u11)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)))) (h1u7)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))))) (h1u3)
          have hDge : ((51102051 : ℕ) : ℚ) ≤ (D' : ℚ) := by
            rw [hDprod]
            have heq : ((51102051 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (1) * ((((7 : ℕ) : ℚ)) ^ (2) * ((((11 : ℕ) : ℚ)) ^ (2) * ((((13 : ℕ) : ℚ)) ^ (2) * (((17 : ℕ) : ℚ)) ^ (1))))) := by norm_num
            rw [heq]
            exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity))))) (by positivity)
          have hKDle : (((52 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((52 : ℕ) : ℚ)) / ((51102051 : ℕ) : ℚ) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
          have hcert : 2 * ((41 : ℕ) : ℚ) + (((52 : ℕ) : ℚ)) / ((51102051 : ℕ) : ℚ) < (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) * (((41 : ℕ) : ℚ) + 1) := by
            norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
          have hmulge : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) * (((41 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) * (((41 : ℕ) : ℚ) + 1) :=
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
    have hcert : 2 * ((41 : ℕ) : ℚ) + (((52 : ℕ) : ℚ)) / ((153153 : ℕ) : ℚ) < (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) * (((41 : ℕ) : ℚ) + 1) := by
      norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
    have hmulge : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) * (((41 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) * (((41 : ℕ) : ℚ) + 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
    linarith [hb2, hmulge, hcert, hKDle]

theorem w20grid_A_3_7_11_13_17_q43 {D' : ℕ} (hD'0 : D' ≠ 0)
    (hsupp : D'.primeFactors = ({3,7,11,13,17} : Finset ℕ))
    (hE0 : (0 : ℚ) ≤ (((43 : ℕ) : ℚ) + 1) * (sigma D' : ℚ) - 2 * ((43 : ℕ) : ℚ) * (D' : ℚ))
    (hEK : (((43 : ℕ) : ℚ) + 1) * (sigma D' : ℚ) - 2 * ((43 : ℕ) : ℚ) * (D' : ℚ) ≤ (((52 : ℕ) : ℚ)))
    (hbig : 100000000 < 43 * D') : False := by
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
      have hcert : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * (1 * 1)))) < (2 * ((43 : ℕ) : ℚ) / (((43 : ℕ) : ℚ) + 1)) := by
        norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
      have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
      linarith [hb1, hmul, hcert]
    · have hlb7 : 2 ≤ D'.factorization 7 := by omega
      by_cases hsp : D'.factorization 11 ≤ 1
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
        have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) ≤ 1 := by
          have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) := by positivity
          linarith [hnn]
        have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ 1 := by
          have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by positivity
          linarith [hnn]
        have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * 1)))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) (h1u17) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u13 (h1u17)) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17))) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u7 (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))
        have hcert : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * 1)))) < (2 * ((43 : ℕ) : ℚ) / (((43 : ℕ) : ℚ) + 1)) := by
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
            have hf7 : (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) ≤ 1 := by
              have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) := by positivity
              linarith [hnn]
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
            have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * (1 * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) (h1u17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u13 (h1u17)) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17))) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u7 (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))
            have hcert : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * (1 * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) < (2 * ((43 : ℕ) : ℚ) / (((43 : ℕ) : ℚ) + 1)) := by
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
              have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ 1 := by
                have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) := by positivity
                linarith [hnn]
              have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) := by
                have h1d : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega))
                linarith [h1d]
              have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ 1 := by
                have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by positivity
                linarith [hnn]
              have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * (1 * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * 1)))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) (h1u17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u13 (h1u17)) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (mul_nonneg h1u7 (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))
              have hcert : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * (1 * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * 1)))) < (2 * ((43 : ℕ) : ℚ) / (((43 : ℕ) : ℚ) + 1)) := by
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
              have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) := by
                have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1) :=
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
              have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num)) (h1u13)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (h1u11)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num)))) (h1u7)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))))) (h1u3)
              have hDge : ((467780313 : ℕ) : ℚ) ≤ (D' : ℚ) := by
                rw [hDprod]
                have heq : ((467780313 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (1) * ((((7 : ℕ) : ℚ)) ^ (3) * ((((11 : ℕ) : ℚ)) ^ (2) * ((((13 : ℕ) : ℚ)) ^ (1) * (((17 : ℕ) : ℚ)) ^ (2))))) := by norm_num
                rw [heq]
                exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity))))) (by positivity)
              have hKDle : (((52 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((52 : ℕ) : ℚ)) / ((467780313 : ℕ) : ℚ) :=
                div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
              have hcert : 2 * ((43 : ℕ) : ℚ) + (((52 : ℕ) : ℚ)) / ((467780313 : ℕ) : ℚ) < (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)))))) * (((43 : ℕ) : ℚ) + 1) := by
                norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
              have hmulge : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)))))) * (((43 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) * (((43 : ℕ) : ℚ) + 1) :=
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
          have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)) (h1u13)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (h1u11)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)))) (h1u7)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))))) (h1u3)
          have hDge : ((51102051 : ℕ) : ℚ) ≤ (D' : ℚ) := by
            rw [hDprod]
            have heq : ((51102051 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (1) * ((((7 : ℕ) : ℚ)) ^ (2) * ((((11 : ℕ) : ℚ)) ^ (2) * ((((13 : ℕ) : ℚ)) ^ (2) * (((17 : ℕ) : ℚ)) ^ (1))))) := by norm_num
            rw [heq]
            exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity))))) (by positivity)
          have hKDle : (((52 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((52 : ℕ) : ℚ)) / ((51102051 : ℕ) : ℚ) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
          have hcert : 2 * ((43 : ℕ) : ℚ) + (((52 : ℕ) : ℚ)) / ((51102051 : ℕ) : ℚ) < (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) * (((43 : ℕ) : ℚ) + 1) := by
            norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
          have hmulge : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) * (((43 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) * (((43 : ℕ) : ℚ) + 1) :=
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
    have hcert : 2 * ((43 : ℕ) : ℚ) + (((52 : ℕ) : ℚ)) / ((153153 : ℕ) : ℚ) < (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) * (((43 : ℕ) : ℚ) + 1) := by
      norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
    have hmulge : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) * (((43 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) * (((43 : ℕ) : ℚ) + 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
    linarith [hb2, hmulge, hcert, hKDle]

theorem w20grid_A_3_7_11_13_17_q47 {D' : ℕ} (hD'0 : D' ≠ 0)
    (hsupp : D'.primeFactors = ({3,7,11,13,17} : Finset ℕ))
    (hE0 : (0 : ℚ) ≤ (((47 : ℕ) : ℚ) + 1) * (sigma D' : ℚ) - 2 * ((47 : ℕ) : ℚ) * (D' : ℚ))
    (hEK : (((47 : ℕ) : ℚ) + 1) * (sigma D' : ℚ) - 2 * ((47 : ℕ) : ℚ) * (D' : ℚ) ≤ (((52 : ℕ) : ℚ)))
    (hbig : 100000000 < 47 * D') : False := by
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
      have hcert : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * (1 * 1)))) < (2 * ((47 : ℕ) : ℚ) / (((47 : ℕ) : ℚ) + 1)) := by
        norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
      have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
      linarith [hb1, hmul, hcert]
    · have hlb7 : 2 ≤ D'.factorization 7 := by omega
      by_cases hsp : D'.factorization 11 ≤ 1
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
        have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) ≤ 1 := by
          have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) := by positivity
          linarith [hnn]
        have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ 1 := by
          have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by positivity
          linarith [hnn]
        have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * 1)))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) (h1u17) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u13 (h1u17)) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17))) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u7 (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))
        have hcert : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * 1)))) < (2 * ((47 : ℕ) : ℚ) / (((47 : ℕ) : ℚ) + 1)) := by
          norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
        have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
        linarith [hb1, hmul, hcert]
      · have hlb11 : 2 ≤ D'.factorization 11 := by omega
        by_cases hsp : D'.factorization 13 ≤ 1
        · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) := by
            have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
              one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
            linarith [h1d]
          have hf7 : (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) ≤ 1 := by
            have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) := by positivity
            linarith [hnn]
          have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ 1 := by
            have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) := by positivity
            linarith [hnn]
          have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) := by
            have h1d : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) :=
              one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega))
            linarith [h1d]
          have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ 1 := by
            have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by positivity
            linarith [hnn]
          have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * (1 * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * 1)))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) (h1u17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u13 (h1u17)) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17))) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u7 (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))
          have hcert : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * (1 * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * 1)))) < (2 * ((47 : ℕ) : ℚ) / (((47 : ℕ) : ℚ) + 1)) := by
            norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
          have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
          linarith [hb1, hmul, hcert]
        · have hlb13 : 2 ≤ D'.factorization 13 := by omega
          by_cases hsp : D'.factorization 17 ≤ 1
          · by_cases hsp : D'.factorization 7 ≤ 2
            · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) := by
                have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                linarith [h1d]
              have hf7 : (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) := by
                have h1d : (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1) ≤ (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 7 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega))
                linarith [h1d]
              have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ 1 := by
                have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) := by positivity
                linarith [hnn]
              have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) ≤ 1 := by
                have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) := by positivity
                linarith [hnn]
              have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) := by
                have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
                linarith [h1d]
              have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * (1 * (1 * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) (h1u17) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u13 (h1u17)) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (mul_nonneg h1u7 (mul_nonneg h1u11 (mul_nonneg h1u13 (h1u17)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))
              have hcert : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * (1 * (1 * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) < (2 * ((47 : ℕ) : ℚ) / (((47 : ℕ) : ℚ) + 1)) := by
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
              have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)) (h1u13)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (h1u11)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)))) (h1u7)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))))) (h1u3)
              have hDge : ((357714357 : ℕ) : ℚ) ≤ (D' : ℚ) := by
                rw [hDprod]
                have heq : ((357714357 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (1) * ((((7 : ℕ) : ℚ)) ^ (3) * ((((11 : ℕ) : ℚ)) ^ (2) * ((((13 : ℕ) : ℚ)) ^ (2) * (((17 : ℕ) : ℚ)) ^ (1))))) := by norm_num
                rw [heq]
                exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity))))) (by positivity)
              have hKDle : (((52 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((52 : ℕ) : ℚ)) / ((357714357 : ℕ) : ℚ) :=
                div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
              have hcert : 2 * ((47 : ℕ) : ℚ) + (((52 : ℕ) : ℚ)) / ((357714357 : ℕ) : ℚ) < (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) * (((47 : ℕ) : ℚ) + 1) := by
                norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
              have hmulge : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) * (((47 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) * (((47 : ℕ) : ℚ) + 1) :=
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
            have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) := by
              have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1) :=
                one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
              linarith [h1d]
            have hf13 : (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) := by
              have h1d : (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1) ≤ (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1) :=
                one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 13 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega))
              linarith [h1d]
            have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) := by
              have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1) :=
                one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
              linarith [h1d]
            have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf7 (mul_le_mul hf11 (mul_le_mul hf13 (hf17) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num)) (h1u13)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (h1u11)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num)))) (h1u7)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))))) (h1u3)
            have hDge : ((868734867 : ℕ) : ℚ) ≤ (D' : ℚ) := by
              rw [hDprod]
              have heq : ((868734867 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (1) * ((((7 : ℕ) : ℚ)) ^ (2) * ((((11 : ℕ) : ℚ)) ^ (2) * ((((13 : ℕ) : ℚ)) ^ (2) * (((17 : ℕ) : ℚ)) ^ (2))))) := by norm_num
              rw [heq]
              exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 7 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 13 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity))))) (by positivity)
            have hKDle : (((52 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((52 : ℕ) : ℚ)) / ((868734867 : ℕ) : ℚ) :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
            have hcert : 2 * ((47 : ℕ) : ℚ) + (((52 : ℕ) : ℚ)) / ((868734867 : ℕ) : ℚ) < (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)))))) * (((47 : ℕ) : ℚ) + 1) := by
              norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
            have hmulge : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)))))) * (((47 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) * (((47 : ℕ) : ℚ) + 1) :=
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
    have hcert : 2 * ((47 : ℕ) : ℚ) + (((52 : ℕ) : ℚ)) / ((153153 : ℕ) : ℚ) < (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) * (((47 : ℕ) : ℚ) + 1) := by
      norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]
    have hmulge : (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)))))) * (((47 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((7 : ℕ) : ℚ)) ^ (D'.factorization 7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((13 : ℕ) : ℚ)) ^ (D'.factorization 13 + 1)) * (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)))))) * (((47 : ℕ) : ℚ) + 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
    linarith [hb2, hmulge, hcert, hKDle]

end Erdos470
