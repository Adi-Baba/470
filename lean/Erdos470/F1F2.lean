import Erdos470.Trichotomy
import Erdos470.Cap276
import Erdos470.RmaxLift
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Tactic

/-! Wave-9 W9-I: F1/F2 finite-check formalization for the Rmax71 trichotomy.

Findings (proved below):
1. `w8LiftHyp` and `w8StepCostHyp` as stated in Trichotomy.lean are FALSE:
   neither carries the admissibility context (`Odd`, `pmax ≤ 23`, `D < q`,
   `2q/(q+1) < I(M) < 2`) that holds at their application site. Counterexamples
   with `M = D` are proved (`w9_not_w8LiftHyp`, `w9_not_w8StepCostHyp`).
   Hence they cannot be "discharged"; the correct move is to add the missing
   context, giving `w9LiftHypCorr` / `w9StepCostHypCorr`, from which the full
   trichotomy assembly is re-proved (`w9_Rmax71_forall_corr`): hypothesis list
   shrinks from 4 (2 of them false) to F1 + F2 + 2 corrected Props.
2. F2 support-list lemma (`w9_support_mem_twelve`): `sigma D + 1 = 2D`,
   `D > 10^8`, odd, 23-smooth implies every support exponent is even `≥ 2`
   and `primeFactors D` is one of the explicit 12 supports (kernel `decide`
   over the 256 subsets of the odd primes `≤ 23`, list-encoded).
3. Lift unconditional slice (`w9_liftBase_of_prodcond`): for `47 < d ≤ 276`
   the cofactor base inequality follows from Cap276's DFS check plus the
   product condition on `A` at `d`.
4. F1 checker infrastructure: `w9DFS` (Cap276 DFS + deficient `prod_lo`
   prune), soundness `w9DFS_sound`, glue `w9RestLo_gamma_le`, and
   `w9F1_of_w9Check`: (checker passes on all deficient `D ≤ 10^8`) → `w8F1`.

ZERO sorry, no native_decide. Namespace Erdos470, names w9*. -/

namespace Erdos470

/-! ## 0. The explicit StepCost counterexample modulus factorization -/

theorem w9fact_eq :
    (3 * 5 * 11 * 13 * 17 ^ 4 : ℕ).factorization
      = Finsupp.single 3 1 + Finsupp.single 5 1 + Finsupp.single 11 1
        + Finsupp.single 13 1 + Finsupp.single 17 4 := by
  have h3 : (3 : ℕ).factorization = Finsupp.single 3 1 :=
    (show Nat.Prime 3 by norm_num).factorization
  have h5 : (5 : ℕ).factorization = Finsupp.single 5 1 :=
    (show Nat.Prime 5 by norm_num).factorization
  have h11 : (11 : ℕ).factorization = Finsupp.single 11 1 :=
    (show Nat.Prime 11 by norm_num).factorization
  have h13 : (13 : ℕ).factorization = Finsupp.single 13 1 :=
    (show Nat.Prime 13 by norm_num).factorization
  have h17 : (17 : ℕ).factorization = Finsupp.single 17 1 :=
    (show Nat.Prime 17 by norm_num).factorization
  rw [Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.factorization_pow, h3, h5, h11, h13, h17]
  ext p
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply]
  by_cases hp17 : p = 17
  · subst hp17; simp
  by_cases hp3 : p = 3
  · subst hp3; simp
  by_cases hp5 : p = 5
  · subst hp5; simp
  by_cases hp11 : p = 11
  · subst hp11; simp
  by_cases hp13 : p = 13
  · subst hp13; simp
  · have e3 : (3 : ℕ) ≠ p := fun e => hp3 e.symm
    have e5 : (5 : ℕ) ≠ p := fun e => hp5 e.symm
    have e11 : (11 : ℕ) ≠ p := fun e => hp11 e.symm
    have e13 : (13 : ℕ) ≠ p := fun e => hp13 e.symm
    have e17 : (17 : ℕ) ≠ p := fun e => hp17 e.symm
    simp [e3, e5, e11, e13, e17]

theorem w9PF : (3 * 5 * 11 * 13 * 17 ^ 4 : ℕ).primeFactors = {3, 5, 11, 13, 17} := by
  have hsupp : (3 * 5 * 11 * 13 * 17 ^ 4 : ℕ).factorization.support
      = {3, 5, 11, 13, 17} := by
    rw [w9fact_eq]
    ext p
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      by_cases h17 : p = 17
      · exact Or.inr (Or.inr (Or.inr (Or.inr h17)))
      by_cases h3 : p = 3
      · exact Or.inl h3
      by_cases h5 : p = 5
      · exact Or.inr (Or.inl h5)
      by_cases h11 : p = 11
      · exact Or.inr (Or.inr (Or.inl h11))
      by_cases h13 : p = 13
      · exact Or.inr (Or.inr (Or.inr (Or.inl h13)))
      · exfalso
        have e3 : (3 : ℕ) ≠ p := fun e => h3 e.symm
        have e5 : (5 : ℕ) ≠ p := fun e => h5 e.symm
        have e11 : (11 : ℕ) ≠ p := fun e => h11 e.symm
        have e13 : (13 : ℕ) ≠ p := fun e => h13 e.symm
        have e17 : (17 : ℕ) ≠ p := fun e => h17 e.symm
        simp [e3, e5, e11, e13, e17] at h
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp
  rw [← Nat.support_factorization]
  exact hsupp

/-! ## 1. `w8LiftHyp` is false as stated (`M = D = 3^18`) -/

theorem w9_not_w8LiftHyp : ¬ w8LiftHyp := by
  intro hLift
  have hbig : 100000000 < 3 ^ 18 := by norm_num
  have hlift : w8LiftCase (3 ^ 18) := by
    refine ⟨3, by norm_num, dvd_pow_self 3 (by norm_num), ?_⟩
    have hfact : (3 ^ 18 : ℕ).factorization 3 = 18 := by
      rw [Nat.factorization_pow, (show Nat.Prime 3 by norm_num).factorization]
      simp
    unfold w8Cofactor
    rw [hfact]
    norm_num
  obtain ⟨p, hp, hpdvd, -, hbase⟩ :=
    hLift (M := 3 ^ 18) (D := 3 ^ 18) (by norm_num) (dvd_refl _) (by norm_num) hbig hlift
  have hp3 : p = 3 := by
    have h1 : p ∣ 3 := hp.dvd_of_dvd_pow hpdvd
    exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h1
  subst hp3
  have hfact : (3 ^ 18 : ℕ).factorization 3 = 18 := by
    rw [Nat.factorization_pow, (show Nat.Prime 3 by norm_num).factorization]
    simp
  have hcof : w8Cofactor (3 ^ 18) 3 = 1 := by
    unfold w8Cofactor
    rw [hfact]
    norm_num
  rw [hcof] at hbase
  have hPsi : Psi 1 (1 + 1) = 1 := by decide
  rw [hPsi] at hbase
  norm_num at hbase

/-! ## 2. `w8StepCostHyp` is false as stated: generic `M = D` refutation -/

/-- `Psi D (D+1) = sigma D` (all divisors of `D` are `≤ D`). -/
theorem w9Psi_self {D : ℕ} (hD0 : 0 < D) : Psi D (D + 1) = sigma D := by
  unfold Psi sigma
  apply Finset.sum_congr rfl
  intro d hd
  rw [Nat.mem_divisors] at hd
  have hdle : d ≤ D := Nat.le_of_dvd hD0 hd.1
  rw [if_pos (by omega)]

/-- For `M = D` the StepCost conclusion disjunction is impossible whenever
`D > 10^8`, `sigma D + 2 ≤ 2D`: `Psi - sigma = 0`, while the step data forces
`log rho ≤ 0` (contradicting `sigma D + 2 ≤ 2D`) and both exceptional deficit
forms are `> 0` (quantitative `w8_phi_ge_quant` / `w8_h_ge_quant` endpoints). -/
theorem w9_stepCost_false_of_MeqD {D : ℕ} (hD0 : 0 < D) (hbig : 100000000 < D)
    (hσ2 : sigma D + 2 ≤ 2 * D) :
    ¬ ((∃ (T : Finset ℕ) (x c : ℕ → ℝ),
        (∀ i ∈ T, -1 < x i) ∧ (∀ i ∈ T, 0 ≤ c i) ∧
        (∀ i ∈ T, (41 / 20) * (D : ℝ) * x i ≤ c i) ∧
        Real.log (2 / ((I D : ℚ) : ℝ)) - Real.log (1 + 1 / (D : ℝ))
          ≤ ∑ i ∈ T, Real.log (1 + x i) ∧
        (∑ i ∈ T, c i) ≤ (Psi D (D + 1) : ℝ) - (sigma D : ℝ) ∧
        (∃ i ∈ T, (2 / 3 : ℝ) ≤ x i * c i))
      ∨ ((57 / 50 : ℝ) ≤ ((I D : ℚ) : ℝ) ∧
        2 * (D : ℝ) * (Real.log (2 / ((I D : ℚ) : ℝ)) - Real.log (1 + 1 / (D : ℝ)))
          + (D : ℝ) * (3 * ((I D : ℚ) : ℝ) - 11 / 3)
          ≤ (Psi D (D + 1) : ℝ) - (sigma D : ℝ))
      ∨ (((w508Imin : ℝ)) ≤ ((I D : ℚ) : ℝ) ∧
        (12 / 5) * (D : ℝ) * (Real.log (2 / ((I D : ℚ) : ℝ)) - Real.log (1 + 1 / (D : ℝ)))
          - (4 / 5) * (D : ℝ) + 3 * (D : ℝ) * (((I D : ℚ) : ℝ) - 1)
          ≤ (Psi D (D + 1) : ℝ) - (sigma D : ℝ))) := by
  intro hcon
  have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
  have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDposR
  have hbigR : (100000000 : ℝ) < (D : ℝ) := by exact_mod_cast hbig
  have hPsi : (Psi D (D + 1) : ℝ) - (sigma D : ℝ) = 0 := by
    rw [w9Psi_self hD0]; simp
  have hσge : D ≤ sigma D := by
    unfold sigma
    exact Finset.single_le_sum (fun e _ => Nat.zero_le e)
      (Nat.mem_divisors.mpr ⟨dvd_refl D, Nat.ne_of_gt hD0⟩)
  have hσposN : 0 < sigma D := by omega
  have hIeq : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
    unfold I; push_cast; ring
  have hIpos : (0 : ℝ) < ((I D : ℚ) : ℝ) := by
    rw [hIeq]
    exact div_pos (by exact_mod_cast hσposN) hDposR
  have hσR : (sigma D : ℝ) + 2 ≤ 2 * (D : ℝ) := by exact_mod_cast hσ2
  have hIlt2 : ((I D : ℚ) : ℝ) < 2 := by
    rw [hIeq, div_lt_iff₀ hDposR]
    linarith
  -- `I < 2D/(D+1)` from `sigma + 2 ≤ 2D`
  have hσD1 : (sigma D : ℝ) * ((D : ℝ) + 1) < 2 * (D : ℝ) ^ 2 := by
    nlinarith [hσR, hDposR]
  have hIthr : ((I D : ℚ) : ℝ) < 2 * (D : ℝ) / ((D : ℝ) + 1) := by
    rw [hIeq, div_lt_div_iff₀ hDposR (by linarith : (0 : ℝ) < (D : ℝ) + 1)]
    nlinarith [hσD1]
  have hlogrho : 0 < Real.log (2 / ((I D : ℚ) : ℝ)) - Real.log (1 + 1 / (D : ℝ)) := by
    have hlt : (1 + 1 / (D : ℝ)) < 2 / ((I D : ℚ) : ℝ) := by
      rw [lt_div_iff₀ hIpos]
      have heq : (1 + 1 / (D : ℝ)) = ((D : ℝ) + 1) / (D : ℝ) := by field_simp
      rw [heq, div_mul_eq_mul_div, div_lt_iff₀ hDposR]
      have h2 : ((I D : ℚ) : ℝ) * ((D : ℝ) + 1) < 2 * (D : ℝ) := by
        rw [hIeq, div_mul_eq_mul_div, div_lt_iff₀ hDposR]
        nlinarith [hσD1]
      linarith [h2]
    have hpos1 : (0 : ℝ) < 1 + 1 / (D : ℝ) := by
      have := one_div_pos.mpr hDposR; linarith
    have := Real.log_lt_log hpos1 hlt
    linarith
  have hlog1 : Real.log (1 + 1 / (D : ℝ)) ≤ 1 / (D : ℝ) :=
    w508_log_one_add_le (by have := one_div_pos.mpr hDposR; linarith)
  rcases hcon with hdata | hlarge | hsmall
  · obtain ⟨T, x, c, hx1, hcnn, hmu, hlogsum, hsumc, -⟩ := hdata
    rw [hPsi] at hsumc
    have hsum0 : ∑ i ∈ T, c i = 0 :=
      le_antisymm hsumc (Finset.sum_nonneg hcnn)
    have hc0 : ∀ i ∈ T, c i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hcnn).mp hsum0
    have hx0 : ∀ i ∈ T, x i ≤ 0 := by
      intro i hi
      by_contra hneg
      push Not at hneg
      have hpos : 0 < (41 / 20) * (D : ℝ) * x i :=
        mul_pos (mul_pos (by norm_num) hDposR) hneg
      have hle := hmu i hi
      rw [hc0 i hi] at hle
      linarith [hle, hpos]
    have hlogle : ∑ i ∈ T, Real.log (1 + x i) ≤ 0 := by
      calc ∑ i ∈ T, Real.log (1 + x i) ≤ ∑ i ∈ T, x i :=
            Finset.sum_le_sum fun i hi => w508_log_one_add_le (hx1 i hi)
        _ ≤ 0 := Finset.sum_nonpos hx0
    linarith [hlogsum, hlogle, hlogrho]
  · obtain ⟨hI57, hdef⟩ := hlarge
    rw [hPsi] at hdef
    have hphi := w8_phi_ge_quant hI57
    have hphiD := mul_le_mul_of_nonneg_left hphi hDposR.le
    have hD16 : (2 : ℝ) < (D : ℝ) * (16 / 1000) := by
      have hpos : (0 : ℝ) < 16 / 1000 := by norm_num
      have hlt := mul_lt_mul_of_pos_right hbigR hpos
      norm_num at hlt ⊢; linarith [hlt]
    have hDD : (D : ℝ) * (1 / (D : ℝ)) = 1 := by field_simp
    nlinarith [hdef, hphiD, hD16, hlog1, hDposR, hDD, hIlt2.le,
      mul_le_mul_of_nonneg_left hlog1 hDposR.le]
  · obtain ⟨hImin, hdef⟩ := hsmall
    rw [hPsi] at hdef
    -- monotonicity of ψ(J) = 3J - 19/5 + (12/5) log (2/J) on Ici Imin
    have hImin27 : (27 / 25 : ℝ) < (w508Imin : ℝ) := by
      have h : ((27 / 25 : ℚ) : ℝ) < ((w508Imin : ℚ) : ℝ) :=
        Rat.cast_lt.mpr w508_Imin_gt
      norm_num at h
      exact h
    have hImin2 : (w508Imin : ℝ) < 2 := by
      have h : ((w508Imin : ℚ) : ℝ) < ((57 / 50 : ℚ) : ℝ) :=
        Rat.cast_lt.mpr w508_Imin_lt_57_50
      norm_num at h
      linarith
    have hmono : StrictMonoOn (fun J : ℝ => 3 * J + (-19 / 5) + (12 / 5) * Real.log (2 / J))
        (Set.Ici (w508Imin : ℝ)) := by
      apply w508_strictMonoOn_affine_log (convex_Ici _)
      · intro x hx; simp only [Set.mem_Ici] at hx; linarith [hx, hImin27]
      · intro x hx
        rw [interior_Ici] at hx
        have hxI : (w508Imin : ℝ) < x := Set.mem_Ioi.mp hx
        have hx0 : (0 : ℝ) < x := by linarith [hxI, hImin27]
        have hlt : (12 / 5 : ℝ) / x < 3 := by
          rw [div_lt_iff₀ hx0]; linarith [hxI, hImin27]
        have he : (12 / 5 : ℝ) * x⁻¹ = 12 / 5 / x := by rw [div_eq_mul_inv]; ring
        rw [he]; linarith
    have hle := hmono.monotoneOn (Set.mem_Ici.mpr (le_refl _))
      (Set.mem_Ici.mpr hImin) hImin
    have hh := w8_h_ge_quant (show (w508Imin : ℝ) ≤ (w508Imin : ℝ) from le_refl _)
    have hψ : (38 / 1000 : ℝ) ≤ 3 * ((I D : ℚ) : ℝ) + (-19 / 5)
        + (12 / 5) * Real.log (2 / ((I D : ℚ) : ℝ)) := by
      have hh' : (38 / 1000 : ℝ) ≤ 4 * (w508Imin : ℝ) - 29 / 5
          + (12 / 5) * Real.log (2 / (w508Imin : ℝ)) := hh
      linarith [hle, hh', hImin2]
    have hψD := mul_le_mul_of_nonneg_left hψ hDposR.le
    have hD38 : (12 / 5 : ℝ) < (D : ℝ) * (38 / 1000) := by
      have hpos : (0 : ℝ) < 38 / 1000 := by norm_num
      have hlt := mul_lt_mul_of_pos_right hbigR hpos
      norm_num at hlt ⊢; linarith [hlt]
    have hlogD : (D : ℝ) * ((12 / 5) * Real.log (1 + 1 / (D : ℝ))) ≤ 12 / 5 := by
      have h1 : (D : ℝ) * ((12 / 5) * Real.log (1 + 1 / (D : ℝ)))
          ≤ (D : ℝ) * ((12 / 5) * (1 / (D : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog1 (by norm_num)) hDposR.le
      have h2 : (D : ℝ) * ((12 / 5) * (1 / (D : ℝ))) = 12 / 5 := by field_simp
      linarith [h1, h2]
    nlinarith [hdef, hψD, hD38, hlogD, hDposR]

/-- Factorization values at the five primes of `D0`, from `w9fact_eq`. -/
theorem w9D0_fact3 : (3 * 5 * 11 * 13 * 17 ^ 4 : ℕ).factorization 3 = 1 := by
  rw [w9fact_eq]; simp

theorem w9D0_fact5 : (3 * 5 * 11 * 13 * 17 ^ 4 : ℕ).factorization 5 = 1 := by
  rw [w9fact_eq]; simp

theorem w9D0_fact11 : (3 * 5 * 11 * 13 * 17 ^ 4 : ℕ).factorization 11 = 1 := by
  rw [w9fact_eq]; simp

theorem w9D0_fact13 : (3 * 5 * 11 * 13 * 17 ^ 4 : ℕ).factorization 13 = 1 := by
  rw [w9fact_eq]; simp

theorem w9D0_fact17 : (3 * 5 * 11 * 13 * 17 ^ 4 : ℕ).factorization 17 = 4 := by
  rw [w9fact_eq]; simp

/-- Explicit `sigma` values at the prime powers dividing `D0`. -/
theorem w9D0_sigma3 : sigma ((3 : ℕ) ^ 1) = 4 := by
  rw [sigma_prime_pow_sum (by norm_num)]; norm_num [Finset.sum_range_succ]

theorem w9D0_sigma5 : sigma ((5 : ℕ) ^ 1) = 6 := by
  rw [sigma_prime_pow_sum (by norm_num)]; norm_num [Finset.sum_range_succ]

theorem w9D0_sigma11 : sigma ((11 : ℕ) ^ 1) = 12 := by
  rw [sigma_prime_pow_sum (by norm_num)]; norm_num [Finset.sum_range_succ]

theorem w9D0_sigma13 : sigma ((13 : ℕ) ^ 1) = 14 := by
  rw [sigma_prime_pow_sum (by norm_num)]; norm_num [Finset.sum_range_succ]

theorem w9D0_sigma17 : sigma ((17 : ℕ) ^ 4) = 88741 := by
  rw [sigma_prime_pow_sum (by norm_num)]
  norm_num [Finset.sum_range_succ]

/-- Residual case and `sigma D0 + 2 ≤ 2 * D0` for the explicit
`D0 = 3·5·11·13·17^4 = 179152545` (via `w508_I_eq_prod`). -/
theorem w9D0_props :
    w8ResidualCase (3 * 5 * 11 * 13 * 17 ^ 4) ∧
    sigma (3 * 5 * 11 * 13 * 17 ^ 4) + 2 ≤ 2 * (3 * 5 * 11 * 13 * 17 ^ 4) := by
  constructor
  · intro p hp hpdvd
    have hmem : p ∈ (3 * 5 * 11 * 13 * 17 ^ 4 : ℕ).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hpdvd, by norm_num⟩
    rw [w9PF] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · unfold w8Cofactor; rw [w9D0_fact3]; norm_num
    · unfold w8Cofactor; rw [w9D0_fact5]; norm_num
    · unfold w8Cofactor; rw [w9D0_fact11]; norm_num
    · unfold w8Cofactor; rw [w9D0_fact13]; norm_num
    · unfold w8Cofactor; rw [w9D0_fact17]; norm_num
  · have hIval : I (3 * 5 * 11 * 13 * 17 ^ 4)
        = ((4 : ℚ) / 3) * ((6 : ℚ) / 5) * ((12 : ℚ) / 11) * ((14 : ℚ) / 13)
          * ((88741 : ℚ) / 83521) := by
      rw [w508_I_eq_prod (by norm_num), w9PF,
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_singleton, w9D0_fact3, w9D0_fact5, w9D0_fact11, w9D0_fact13,
        w9D0_fact17, w9D0_sigma3, w9D0_sigma5, w9D0_sigma11, w9D0_sigma13,
        w9D0_sigma17]
      norm_num
    have hσeq : (sigma (3 * 5 * 11 * 13 * 17 ^ 4) : ℚ)
        = (((4 : ℚ) / 3) * ((6 : ℚ) / 5) * ((12 : ℚ) / 11) * ((14 : ℚ) / 13)
          * ((88741 : ℚ) / 83521)) * ((3 * 5 * 11 * 13 * 17 ^ 4 : ℕ) : ℚ) := by
      have h1 : (sigma (3 * 5 * 11 * 13 * 17 ^ 4) : ℚ)
          / ((3 * 5 * 11 * 13 * 17 ^ 4 : ℕ) : ℚ)
          = ((4 : ℚ) / 3) * ((6 : ℚ) / 5) * ((12 : ℚ) / 11) * ((14 : ℚ) / 13)
            * ((88741 : ℚ) / 83521) := hIval
      rw [div_eq_iff (by norm_num : ((3 * 5 * 11 * 13 * 17 ^ 4 : ℕ) : ℚ) ≠ 0)] at h1
      linarith [h1]
    have hσQ : (sigma (3 * 5 * 11 * 13 * 17 ^ 4) : ℚ) + 2
        ≤ 2 * ((3 * 5 * 11 * 13 * 17 ^ 4 : ℕ) : ℚ) := by
      rw [hσeq]; norm_num
    exact_mod_cast hσQ

theorem w9_not_w8StepCostHyp : ¬ w8StepCostHyp := by
  intro hStep
  obtain ⟨hres, hσ2⟩ := w9D0_props
  have hcon := hStep (M := 3 * 5 * 11 * 13 * 17 ^ 4) (D := 3 * 5 * 11 * 13 * 17 ^ 4)
    (by norm_num) (dvd_refl _) (by norm_num) hres hσ2
  exact w9_stepCost_false_of_MeqD (by norm_num) (by norm_num) hσ2 hcon

/-! ## 3. Corrected lift/step-cost hypotheses (admissibility context restored) -/

/-- **Corrected LiftHyp**: `w8LiftHyp` plus the admissibility context present
at its application site (`Odd M`, `pmax ≤ 23`, `D < q`, `2q/(q+1) < I(M) < 2`).
The uncontextualized `w8LiftHyp` is false (§1). -/
def w9LiftHypCorr : Prop := ∀ {M D q : ℕ}, M ≠ 0 → Odd M →
  (∀ p : ℕ, p.Prime → p ∣ M → p ≤ 23) → D ∣ M → 0 < D →
  100000000 < D → w8LiftCase D → D < q →
  2 * (q : ℚ) / ((q : ℚ) + 1) < I M → I M < 2 →
  ∃ p, p.Prime ∧ p ∣ D ∧ w8Cofactor D p < 12 * p ∧
    2 * ((w8Cofactor D p : ℕ) : ℤ) + 47
      ≤ (Psi (w8Cofactor M p) (w8Cofactor D p + 1) : ℤ)

/-- **Corrected StepCostHyp**: `w8StepCostHyp` plus the same admissibility
context. The uncontextualized `w8StepCostHyp` is false (§2: `M = D` gives
`Psi - sigma = 0` while every deficit form is `> 0`). -/
def w9StepCostHypCorr : Prop := ∀ {M D q : ℕ}, M ≠ 0 → Odd M →
  (∀ p : ℕ, p.Prime → p ∣ M → p ≤ 23) → D ∣ M →
  100000000 < D → w8ResidualCase D → sigma D + 2 ≤ 2 * D →
  D < q → 2 * (q : ℚ) / ((q : ℚ) + 1) < I M → I M < 2 →
  ((∃ (T : Finset ℕ) (x c : ℕ → ℝ),
      (∀ i ∈ T, -1 < x i) ∧ (∀ i ∈ T, 0 ≤ c i) ∧
      (∀ i ∈ T, (41 / 20) * (D : ℝ) * x i ≤ c i) ∧
      Real.log (2 / ((I D : ℚ) : ℝ)) - Real.log (1 + 1 / (D : ℝ))
        ≤ ∑ i ∈ T, Real.log (1 + x i) ∧
      (∑ i ∈ T, c i) ≤ (Psi M (D + 1) : ℝ) - (sigma D : ℝ) ∧
      (∃ i ∈ T, (2 / 3 : ℝ) ≤ x i * c i))
    ∨ ((57 / 50 : ℝ) ≤ ((I D : ℚ) : ℝ) ∧
      2 * (D : ℝ) * (Real.log (2 / ((I D : ℚ) : ℝ)) - Real.log (1 + 1 / (D : ℝ)))
        + (D : ℝ) * (3 * ((I D : ℚ) : ℝ) - 11 / 3)
        ≤ (Psi M (D + 1) : ℝ) - (sigma D : ℝ))
    ∨ (((w508Imin : ℝ)) ≤ ((I D : ℚ) : ℝ) ∧
      (12 / 5) * (D : ℝ) * (Real.log (2 / ((I D : ℚ) : ℝ)) - Real.log (1 + 1 / (D : ℝ)))
        - (4 / 5) * (D : ℝ) + 3 * (D : ℝ) * (((I D : ℚ) : ℝ) - 1)
        ≤ (Psi M (D + 1) : ℝ) - (sigma D : ℝ)))

theorem w9LiftHypCorr_of_w8LiftHyp (h : w8LiftHyp) : w9LiftHypCorr := by
  intro M D q hM _ _ hD hD0 hbig hl _ _ _
  exact h hM hD hD0 hbig hl

theorem w9StepCostHypCorr_of_w8StepCostHyp (h : w8StepCostHyp) : w9StepCostHypCorr := by
  intro M D q hM _ _ hD hbig hres hσ2 _ _ _
  exact h hM hD hbig hres hσ2

theorem w9_lift_of_liftCorr (hLift : w9LiftHypCorr) {M D q : ℕ} (hM : M ≠ 0)
    (hodd : Odd M) (hpmax : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ 23)
    (hD : D ∣ M) (hD0 : 0 < D) (hDgt : 100000000 < D) (hl : w8LiftCase D)
    (hDq : D < q) (hIlo : 2 * (q : ℚ) / ((q : ℚ) + 1) < I M) (hIhi : I M < 2) :
    71 ≤ slack M D := by
  obtain ⟨p, hp, _hpD, _hdlt, hbase⟩ :=
    hLift hM hodd hpmax hD hD0 hDgt hl hDq hIlo hIhi
  obtain ⟨A, a, d, i, hA, hpA, hMeq, hDeq, hia, hdEq, hAEq⟩ :=
    w8_decomp hM (Nat.ne_of_gt hD0) hp hD
  rw [← hdEq, ← hAEq] at hbase
  have h := w508_Psi_ge_twoD_add_47_lift hA hp hpA hia hbase
  rw [hMeq, hDeq]
  unfold slack
  linarith [h]

theorem w9_residual_of_stepCorr (hStep : w9StepCostHypCorr) {M D q : ℕ}
    (hM : M ≠ 0) (hodd : Odd M)
    (hpmax : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ 23)
    (hD : D ∣ M) (hD0 : 0 < D) (hDgt : 100000000 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hDq : D < q) (hIlo : 2 * (q : ℚ) / ((q : ℚ) + 1) < I M) (hIhi : I M < 2) :
    71 ≤ slack M D := by
  have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
  have hσge : D ≤ sigma D := by
    unfold sigma
    exact Finset.single_le_sum (fun e _ => Nat.zero_le e)
      (Nat.mem_divisors.mpr ⟨dvd_refl D, Nat.ne_of_gt hD0⟩)
  have hσposN : 0 < sigma D := by omega
  have hIeq : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
    unfold I; push_cast; ring
  have hIpos : (0 : ℝ) < ((I D : ℚ) : ℝ) := by
    rw [hIeq]
    exact div_pos (by exact_mod_cast hσposN) hDposR
  have hΔeq : (2 * (D : ℝ) - (sigma D : ℝ))
      = (D : ℝ) * (2 - ((I D : ℚ) : ℝ)) := by
    rw [hIeq]; field_simp
  have hDgtR : (100000000 : ℝ) < (D : ℝ) := by exact_mod_cast hDgt
  rcases hStep hM hodd hpmax hD hDgt hres hσ2 hDq hIlo hIhi with hdata | hlarge | hsmall
  · obtain ⟨T, x, c, hx1, hcnn, hmu, hlogsum, hsumc, hstep⟩ := hdata
    have hresR := w8_residual_of_stepdata (D := (D : ℝ)) (I := ((I D : ℚ) : ℝ))
      (C := (Psi M (D + 1) : ℝ) - (sigma D : ℝ))
      (Δ := 2 * (D : ℝ) - (sigma D : ℝ)) T x c hDgtR hIpos hΔeq
      hx1 hcnn hmu hlogsum hsumc hstep
    exact w8_slack71_of_real rfl rfl hresR
  · obtain ⟨hI57, hdef⟩ := hlarge
    have hresR := w8_exceptional_large hDgtR hI57 hdef
    exact w8_slack71_of_real rfl (hΔeq.symm) hresR
  · obtain ⟨hImin, hdef⟩ := hsmall
    have hresR := w8_exceptional_small hDgtR hImin hdef
    exact w8_slack71_of_real rfl (hΔeq.symm) hresR

/-- **(Rmax71) modulo F1, F2 and the two corrected hypotheses** (the w8
four-hypothesis discharge `w8_Rmax71_forall` with the two false Props
replaced by their contextual corrections). -/
theorem w9_Rmax71_forall_corr (hF1 : w8F1) (hF2 : w8F2)
    (hLift : w9LiftHypCorr) (hStep : w9StepCostHypCorr) {M D q : ℕ} (hM : M ≠ 0)
    (hodd : Odd M) (hpmax : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ 23)
    (hD : D ∣ M) (h47 : 47 < D) (hDq : D < q)
    (hIlo : 2 * (q : ℚ) / ((q : ℚ) + 1) < I M) (hIhi : I M < 2) :
    71 ≤ slack M D := by
  by_cases hle : D ≤ 100000000
  · by_cases h276 : D ≤ 276
    · exact w7_slack71_of_le_276 hM hodd hpmax hD h276 h47 hDq hIlo
    · exact hF1 hM hodd hpmax hD hle h47 hDq hIlo hIhi
  · push Not at hle
    have hD0 : 0 < D := by omega
    have hσ := w8_sigma_lt_twoD hM hD hD0 hIhi
    rcases w8_lift_or_residual D with hl | hr
    · exact w9_lift_of_liftCorr hLift hM hodd hpmax hD hD0 hle hl hDq hIlo hIhi
    · by_cases hΔ2 : sigma D + 2 ≤ 2 * D
      · exact w9_residual_of_stepCorr hStep hM hodd hpmax hD hD0 hle hr hΔ2
          hDq hIlo hIhi
      · exfalso
        have hσeq : sigma D + 1 = 2 * D := by omega
        exact hF2 hle (Odd.of_dvd_nat hodd hD)
          (fun p hp hd => hpmax p hp (dvd_trans hd hD)) hσeq

theorem w9_Psi_ge_twoD_add_47_corr (hF1 : w8F1) (hF2 : w8F2)
    (hLift : w9LiftHypCorr) (hStep : w9StepCostHypCorr) {M D q : ℕ} (hM : M ≠ 0)
    (hodd : Odd M) (hpmax : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ 23)
    (hD : D ∣ M) (h47 : 47 < D) (hDq : D < q)
    (hIlo : 2 * (q : ℚ) / ((q : ℚ) + 1) < I M) (hIhi : I M < 2) :
    2 * D + 47 ≤ Psi M (D + 1) := by
  have h := w9_Rmax71_forall_corr hF1 hF2 hLift hStep hM hodd hpmax hD h47 hDq
    hIlo hIhi
  have hz := w8_Psi_ge_of_slack71 h
  exact_mod_cast hz

/-! ## 4. Lift unconditional slice: cofactor base from Cap276 check + product -/

/-- Cofactor base inequality at `47 < d ≤ 276` from the Cap276 DFS check at
`d` (integrated `w7CheckD` values / `sigma` case) plus the product condition
`2d/(d+1) < ∏ f*_p(γ_p)` on `A` at `d`. This is the unconditional part of the
lift case; the remaining input is exactly that product condition for the
cofactor pattern (wave6_05 §3 branches A/B/C), packaged in `w9LiftHypCorr`. -/
theorem w9_liftBase_of_prodcond {A d : ℕ} (hA : A ≠ 0) (hodd : Odd A)
    (hpmaxA : ∀ p : ℕ, p.Prime → p ∣ A → p ≤ 23)
    (hdA : d ∣ A) (hdpos : 0 < d) (h47 : 47 < d) (h276 : d ≤ 276)
    (hprod : (2 * (d : ℚ)) / ((d : ℚ) + 1)
      < w7RestQ d w7P8 (w7P8.map (w7Gamma A d))) :
    2 * d + 47 ≤ Psi A (d + 1) := by
  have hsmooth : ∀ p : ℕ, p.Prime → p ∣ d → p ∈ w7P8 :=
    fun p hp hdvd => w7mem_P8 hodd hpmaxA hp (dvd_trans hdvd hdA)
  rcases w7_classify71 h276 h47 (Odd.of_dvd_nat hodd hdA) hsmooth with hσ | hmem
  · have hPsiσ : sigma d ≤ Psi A (d + 1) := w03_psi_ge_sigma hA hdA hdpos
    omega
  · have hcheck : w7CheckD d = true := w7CheckD_of_mem hmem
    have hprodGt : (2 * (d : ℚ)) / ((d : ℚ) + 1)
        < ((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)
          * w7RestQ d w7P8 (w7P8.map (w7Gamma A d)) := by
      simp only [Nat.cast_one, div_one, one_mul]
      exact hprod
    have hD0 : d ≠ 0 := Nat.ne_of_gt hdpos
    have hsound := w7DFS_sound (D := d) (target := 47) w7P8 (w7P8.map (w7Gamma A d))
      1 1 [1] 1 (by simp) w7P8_nodup w7P8_prime
      (fun q _ => by simp) one_ne_zero
      (fun e he => by
        simp only [List.mem_singleton] at he
        subst he
        exact ⟨one_dvd 1, hdpos⟩)
      (by simp) one_pos one_pos
      (w7zip_align (fun p hpP8 => w7Gamma_mem_options hA hD0 hdA (w7P8_prime p hpP8)))
      hprodGt hcheck
    rw [one_mul, w7Nprod_gamma_eq hA hodd hpmaxA,
      w7PsiComp_eq (w508Capped_ne_zero hA), ← w508_Psi_eq_capped hA] at hsound
    exact hsound

/-! ## 5. F2: support-list lemma for `sigma D + 1 = 2D`, `D > 10^8` -/

/-- All sublists of `L` (as lists, in `L`-order). -/
def w9Subsets : List ℕ → List (List ℕ)
  | [] => [[]]
  | p :: r => w9Subsets r ++ (w9Subsets r).map (p :: ·)

/-- Sentinel product over a list: `∏ p/(p-1)`. -/
def w9LsuppL (S : List ℕ) : ℚ := (S.map (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1))).prod

def w9fp2 (p : ℕ) : ℚ := (1 + (p : ℚ) + (p : ℚ) ^ 2) / (p : ℚ) ^ 2

/-- `∏ f_p(2)` over a list, `f_p(2) = (1+p+p²)/p²`. -/
def w9F2prodL (S : List ℕ) : ℚ := (S.map w9fp2).prod

/-- Finset forms of the two products. -/
def w9LsuppF (S : Finset ℕ) : ℚ := ∏ p ∈ S, (p : ℚ) / ((p : ℚ) - 1)

def w9F2prodF (S : Finset ℕ) : ℚ := ∏ p ∈ S, w9fp2 p

/-- The 12 surviving supports (wave6_05 §4.1), as finsets. -/
def w9Supp12f : Finset (Finset ℕ) :=
  {{3, 5, 11}, {3, 5, 13}, {3, 5, 17, 23}, {3, 5, 19, 23}, {3, 7, 11, 13},
   {3, 7, 11, 17}, {3, 7, 11, 19}, {3, 7, 11, 23}, {3, 7, 13, 17}, {3, 7, 13, 19},
   {3, 7, 17, 19, 23}, {3, 11, 13, 17, 19}}

theorem w9ne_of_mem_erase {x p : ℕ} {l : List ℕ} (hnd : l.Nodup)
    (h : x ∈ l.erase p) : x ≠ p := by
  induction l with
  | nil => simp at h
  | cons a r ih =>
    have hnd_cons := List.nodup_cons.mp hnd
    by_cases hap : a = p
    · subst hap
      rw [List.erase_cons_head] at h
      rw [Ne, eq_comm]
      exact fun hcontra => hnd_cons.1 (hcontra ▸ h)
    · rw [List.erase_cons_tail (by simp [hap])] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact hap
      · exact ih hnd_cons.2 h

/-- Every nodup sublist of `L` is a permutation of a member of `w9Subsets L`. -/
theorem w9exists_perm_mem_subsets : ∀ {L l : List ℕ}, l.Nodup → (∀ x ∈ l, x ∈ L) →
    ∃ l' ∈ w9Subsets L, List.Perm l' l := by
  intro L
  induction L with
  | nil =>
    intro l _ hsub
    cases l with
    | nil => exact ⟨[], by simp [w9Subsets], List.Perm.refl []⟩
    | cons a l' => have := hsub a (by simp); simp at this
  | cons p r ih =>
    intro l hnd hsub
    by_cases hp : p ∈ l
    · have herase_nd : (l.erase p).Nodup := hnd.erase p
      obtain ⟨l'', hl''mem, hl''perm⟩ := ih herase_nd (by
        intro x hx
        have hxl : x ∈ l := List.mem_of_mem_erase hx
        have hxne : x ≠ p := w9ne_of_mem_erase hnd hx
        have := hsub x hxl
        simp only [List.mem_cons] at this
        rcases this with rfl | hxr
        · exact absurd rfl hxne
        · exact hxr)
      refine ⟨p :: l'', ?_, ?_⟩
      · show p :: l'' ∈ w9Subsets r ++ (w9Subsets r).map (p :: ·)
        exact List.mem_append_right _ (List.mem_map.mpr ⟨l'', hl''mem, rfl⟩)
      · exact (List.Perm.cons p hl''perm).trans (List.perm_cons_erase hp).symm
    · obtain ⟨l'', hl''mem, hl''perm⟩ := ih hnd (by
        intro x hx
        have := hsub x hx
        simp only [List.mem_cons] at this
        rcases this with rfl | hxr
        · exact absurd hx hp
        · exact hxr)
      refine ⟨l'', ?_, hl''perm⟩
      show l'' ∈ w9Subsets r ++ (w9Subsets r).map (p :: ·)
      exact List.mem_append_left _ hl''mem

/-- Sentinel form of the prime-power abundancy factor:
`σ(p^α)/p^α = (p/(p-1))·(1 - p^{-(α+1)})` in ℚ. -/
theorem w9factor_eq {p α : ℕ} (hp : p.Prime) :
    (sigma (p ^ α) : ℚ) / (p ^ α : ℚ)
      = ((p : ℚ) / ((p : ℚ) - 1)) * (1 - ((p : ℚ) ^ (α + 1))⁻¹) := by
  have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hpm1 : ((p : ℚ) - 1) ≠ 0 := by linarith
  have hpa : ((p : ℚ) ^ α) ≠ 0 := by positivity
  have hgeom : ((∑ i ∈ Finset.range (α + 1), (p : ℚ) ^ i)) * ((p : ℚ) - 1)
      = (p : ℚ) ^ (α + 1) - 1 := geom_sum_mul (p : ℚ) (α + 1)
  rw [sigma_prime_pow_sum hp]
  have hcast : ((∑ i ∈ Finset.range (α + 1), p ^ i : ℕ) : ℚ)
      = ∑ i ∈ Finset.range (α + 1), (p : ℚ) ^ i := by push_cast; rfl
  rw [hcast]
  have hsucc : (p : ℚ) * (p : ℚ) ^ α = (p : ℚ) ^ (α + 1) := (pow_succ' (p : ℚ) α).symm
  have h1 : (∑ i ∈ Finset.range (α + 1), (p : ℚ) ^ i)
      = ((p : ℚ) ^ (α + 1) - 1) / ((p : ℚ) - 1) := by
    rw [eq_div_iff hpm1]
    linarith [hgeom]
  have h2 : ((p : ℚ) ^ (α + 1) - 1) / ((p : ℚ) - 1) / (p : ℚ) ^ α
      = ((p : ℚ) ^ (α + 1) - 1) / (((p : ℚ) - 1) * (p : ℚ) ^ α) := by
    rw [div_div]
  have h3 : (1 : ℚ) - ((p : ℚ) ^ (α + 1))⁻¹
      = ((p : ℚ) ^ (α + 1) - 1) / (p : ℚ) ^ (α + 1) := by
    have hne : ((p : ℚ) ^ (α + 1)) ≠ 0 := by positivity
    field_simp
  rw [h1, h2, h3, ← hsucc]
  field_simp

theorem w9fp2_eq {p : ℕ} (hp : p.Prime) :
    w9fp2 p = (sigma (p ^ 2) : ℚ) / (p ^ 2 : ℚ) := by
  rw [sigma_prime_pow_sum hp]
  unfold w9fp2
  norm_num [Finset.sum_range_succ]

/-- `sigma D` as the product over prime factors (ℕ form, from `w508_I_eq_prod`). -/
theorem w9sigma_prod {D : ℕ} (hD : D ≠ 0) :
    sigma D = ∏ p ∈ D.primeFactors, sigma (p ^ D.factorization p) := by
  rw [sigma_eq_arith,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
      (k := 1) hD]
  apply Finset.prod_congr rfl
  intro p hp
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  simp only [mul_one]
  rw [sigma_prime_pow_sum hpprime]

/-- `sigma D` odd forces every support exponent even (hence `≥ 2`). -/
theorem w9even_exp_of_odd_sigma {D : ℕ} (hD : D ≠ 0) (hoddD : Odd D)
    (hσ : Odd (sigma D)) :
    ∀ p ∈ D.primeFactors, Even (D.factorization p) ∧ 2 ≤ D.factorization p := by
  intro p hp
  obtain ⟨hpprime, hpdvd, -⟩ := Nat.mem_primeFactors.mp hp
  have hpodd : Odd p := by
    have hne2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨k, hk⟩ := hoddD
      obtain ⟨m, hm⟩ := hpdvd
      omega
    exact hpprime.odd_of_ne_two hne2
  have hσp : Odd (sigma (p ^ D.factorization p)) := by
    by_contra hcon
    have heven : Even (sigma (p ^ D.factorization p)) := Nat.not_odd_iff_even.mp hcon
    rw [w9sigma_prod hD] at hσ
    have hdvd : sigma (p ^ D.factorization p)
        ∣ ∏ q ∈ D.primeFactors, sigma (q ^ D.factorization q) :=
      Finset.dvd_prod_of_mem _ hp
    exact (Nat.not_even_iff_odd.mpr hσ) (heven.trans_dvd hdvd)
  have hsumodd : Odd (∑ i ∈ Finset.range (D.factorization p + 1), p ^ i) := by
    rwa [sigma_prime_pow_sum hpprime] at hσp
  have hcard : Odd (D.factorization p + 1) := by
    have h := (Finset.odd_sum_iff_odd_card_odd (fun i => p ^ i)).mp hsumodd
    have hfilter : {x ∈ Finset.range (D.factorization p + 1) | Odd (p ^ x)}
        = Finset.range (D.factorization p + 1) := by
      apply Finset.filter_true_of_mem
      intro i _
      exact hpodd.pow
    rw [hfilter, Finset.card_range] at h
    exact h
  have heven : Even (D.factorization p) := by
    obtain ⟨k, hk⟩ := hcard
    exact ⟨k, by omega⟩
  have hpos : 1 ≤ D.factorization p := by
    have hne : D.factorization p ≠ 0 := by
      rw [← Nat.support_factorization] at hp
      exact Finsupp.mem_support_iff.mp hp
    omega
  exact ⟨heven, by obtain ⟨k, hk⟩ := heven; omega⟩

theorem w9LsuppL_apply_form (S : List ℕ) :
    w9LsuppL S = (S.map (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1))).prod := rfl

theorem w9LsuppL_cons (a : ℕ) (r : List ℕ) :
    w9LsuppL (a :: r) = ((a : ℚ) / ((a : ℚ) - 1)) * w9LsuppL r := by
  simp [w9LsuppL]

theorem w9F2prodL_cons (a : ℕ) (r : List ℕ) :
    w9F2prodL (a :: r) = w9fp2 a * w9F2prodL r := by
  simp [w9F2prodL]

/-- Sentinel product as a quotient of natural products (list form). -/
theorem w9LsuppL_eq_div : ∀ (S : List ℕ), (∀ p ∈ S, 2 ≤ p) →
    w9LsuppL S = ((S.prod : ℕ) : ℚ) / (((S.map (· - 1)).prod : ℕ) : ℚ) := by
  intro S
  induction S with
  | nil => intro _; simp [w9LsuppL]
  | cons a r ih =>
    intro hS
    have ha2 : 2 ≤ a := hS a (by simp)
    have hr : ∀ p ∈ r, 2 ≤ p := fun q hq => hS q (by simp [hq])
    have hcast1 : (((a - 1 : ℕ)) : ℚ) = (a : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [w9LsuppL_cons, ih hr, List.prod_cons, List.map_cons, List.prod_cons]
    push_cast
    rw [hcast1, div_mul_div_comm]

/-- `∏ f_p(2)` as a quotient of natural products (list form). -/
theorem w9F2prodL_eq_div : ∀ (S : List ℕ),
    w9F2prodL S = (((S.map (fun p => 1 + p + p ^ 2)).prod : ℕ) : ℚ)
      / (((S.map (fun p => p ^ 2)).prod : ℕ) : ℚ) := by
  intro S
  induction S with
  | nil => simp [w9F2prodL]
  | cons a r ih =>
    have hcast : w9fp2 a = (((1 + a + a ^ 2 : ℕ)) : ℚ) / (((a ^ 2 : ℕ)) : ℚ) := by
      unfold w9fp2
      push_cast
      ring
    rw [w9F2prodL_cons, hcast, ih, List.map_cons, List.prod_cons,
      List.map_cons, List.prod_cons]
    push_cast
    rw [div_mul_div_comm]

/-- The kernel-decidable filter over the 256 sublists of `w7P8` (conditions
cross-multiplied in ℕ, as kernel `ℚ` arithmetic does not reduce):
exactly the 12 supports of wave6_05 §4.1 survive. -/
def w9Filt12 : List (List ℕ) :=
  (w9Subsets w7P8).filter (fun S =>
    decide ((2 * 100000000 - 1) * ((S.map (· - 1)).prod) < 100000000 * S.prod ∧
      (S.map (fun p => 1 + p + p ^ 2)).prod < 2 * (S.map (fun p => p ^ 2)).prod))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6400000 in
theorem w9Filt12_eq : w9Filt12 =
    [[3, 11, 13, 17, 19], [3, 7, 17, 19, 23], [3, 7, 13, 19], [3, 7, 13, 17],
     [3, 7, 11, 23], [3, 7, 11, 19], [3, 7, 11, 17], [3, 7, 11, 13],
     [3, 5, 19, 23], [3, 5, 17, 23], [3, 5, 13], [3, 5, 11]] := by
  decide

/-- **F2 support-list lemma**: `sigma D + 1 = 2D`, `D > 10^8`, odd, 23-smooth
implies `primeFactors D` is one of the 12 explicit supports and every support
exponent is even, `≥ 2`. (The remaining step — the distinguished-prime
recursion emptying each of the 12 supports — stays as `w8F2` debt.) -/
theorem w9_support_mem_twelve {D : ℕ} (hbig : 100000000 < D) (hodd : Odd D)
    (hpmax : ∀ p : ℕ, p.Prime → p ∣ D → p ≤ 23) (hσD : sigma D + 1 = 2 * D) :
    D.primeFactors ∈ w9Supp12f ∧
    ∀ p ∈ D.primeFactors, Even (D.factorization p) ∧ 2 ≤ D.factorization p := by
  have hD0 : D ≠ 0 := by omega
  have hoddσ : Odd (sigma D) := ⟨D - 1, by omega⟩
  have hexp := w9even_exp_of_odd_sigma hD0 hodd hoddσ
  refine ⟨?_, hexp⟩
  have hIQ : I D = 2 - 1 / (D : ℚ) := by
    have hσQ : (sigma D : ℚ) + 1 = 2 * (D : ℚ) := by exact_mod_cast hσD
    unfold I
    field_simp
    linarith
  have hPFsub : D.primeFactors ⊆ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) := by
    intro p hp
    obtain ⟨hpprime, hpdvd, -⟩ := Nat.mem_primeFactors.mp hp
    have hp23 : p ≤ 23 := hpmax p hpprime hpdvd
    have hp2 : 2 ≤ p := hpprime.two_le
    have hne2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨k, hk⟩ := hodd
      obtain ⟨m, hm⟩ := hpdvd
      omega
    interval_cases p <;> simp_all <;> norm_num at hpprime
  -- PF nonempty
  have hPFne : D.primeFactors.Nonempty := by
    obtain ⟨p, hpprime, hpdvd⟩ := Nat.exists_prime_and_dvd (n := D) (by omega)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hpprime, hpdvd, hD0⟩⟩
  -- Lsupp > I(D)
  have hIltL : I D < w9LsuppF D.primeFactors := by
    rw [w508_I_eq_prod hD0]
    unfold w9LsuppF
    apply Finset.prod_lt_prod
    · intro p hp
      have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hσpos : 0 < sigma (p ^ D.factorization p) := by
        rw [sigma_prime_pow_sum hpprime]
        exact Finset.sum_pos (fun i _ => pow_pos hpprime.pos i)
          ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      exact div_pos (by exact_mod_cast hσpos)
        (by exact_mod_cast pow_pos hpprime.pos _)
    · intro p hp
      have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      exact le_of_lt (w508_sigma_prime_pow_div_lt hpprime)
    · obtain ⟨p, hp⟩ := hPFne
      exact ⟨p, hp, w508_sigma_prime_pow_div_lt (Nat.prime_of_mem_primeFactors hp)⟩
  have hLgt : 2 - 1 / (100000000 : ℚ) < w9LsuppF D.primeFactors := by
    have h1 : (1 : ℚ) / (D : ℚ) < 1 / 100000000 := by
      apply one_div_lt_one_div_of_lt (by norm_num)
      exact_mod_cast hbig
    rw [hIQ] at hIltL
    linarith
  -- F2prod ≤ I(D) < 2
  have hF2lt : w9F2prodF D.primeFactors < 2 := by
    have hle : w9F2prodF D.primeFactors ≤ I D := by
      rw [w508_I_eq_prod hD0]
      unfold w9F2prodF
      apply Finset.prod_le_prod
      · intro p hp
        have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
        unfold w9fp2
        positivity
      · intro p hp
        have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
        obtain ⟨-, hα2⟩ := hexp p hp
        rw [w9fp2_eq hpprime, w9factor_eq hpprime (α := 2), w9factor_eq hpprime]
        have hp1 : (1 : ℚ) < p := by exact_mod_cast hpprime.one_lt
        have hple : (p : ℚ) ^ 3 ≤ (p : ℚ) ^ (D.factorization p + 1) :=
          pow_le_pow_right₀ (by linarith) (by omega)
        have hinv : ((p : ℚ) ^ (D.factorization p + 1))⁻¹ ≤ ((p : ℚ) ^ 3)⁻¹ :=
          inv_anti₀ (by positivity) hple
        have hnn : (0 : ℚ) ≤ (p : ℚ) / ((p : ℚ) - 1) := by
          apply div_nonneg (by positivity)
          have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hpprime.two_le
          linarith
        have hsub : (1 : ℚ) - ((p : ℚ) ^ 3)⁻¹ ≤ 1 - ((p : ℚ) ^ (D.factorization p + 1))⁻¹ := by
          linarith [hinv]
        exact mul_le_mul_of_nonneg_left hsub hnn
    rw [hIQ] at hle
    have hpos : (0 : ℚ) < 1 / (D : ℚ) := by
      apply one_div_pos.mpr
      exact_mod_cast (by omega : 0 < D)
    linarith
  -- transfer to lists via a permutation of PF.toList in w9Subsets w7P8
  obtain ⟨l', hl'mem, hl'perm⟩ := w9exists_perm_mem_subsets
    (l := D.primeFactors.toList) (L := w7P8) (Finset.nodup_toList _) (by
      intro x hx
      rw [Finset.mem_toList] at hx
      have hx28 := hPFsub hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx28
      simp only [w7P8, List.mem_cons, List.mem_singleton]
      tauto)
  have hLlist : w9LsuppL l' = w9LsuppF D.primeFactors := by
    rw [w9LsuppL_apply_form]
    unfold w9LsuppF
    rw [← Finset.prod_map_toList]
    exact List.Perm.prod_eq (hl'perm.map (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)))
  have hFlist : w9F2prodL l' = w9F2prodF D.primeFactors := by
    unfold w9F2prodL w9F2prodF
    rw [← Finset.prod_map_toList]
    exact List.Perm.prod_eq (hl'perm.map w9fp2)
  have hl'2le : ∀ p ∈ l', 2 ≤ p := by
    intro x hx
    have hxPF : x ∈ D.primeFactors := by
      have : x ∈ D.primeFactors.toList := hl'perm.mem_iff.mp hx
      rwa [Finset.mem_toList] at this
    exact (Nat.prime_of_mem_primeFactors hxPF).two_le
  have hNat1 : (2 * 100000000 - 1) * ((l'.map (· - 1)).prod) < 100000000 * l'.prod := by
    have hQposN : 0 < (l'.map (· - 1)).prod := by
      apply List.prod_pos
      intro y hy
      simp only [List.mem_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have := hl'2le x hx
      omega
    have hℚ1 : ((2 * 100000000 - 1 : ℕ) : ℚ) / (100000000 : ℚ)
        < ((l'.prod : ℕ) : ℚ) / (((l'.map (· - 1)).prod : ℕ) : ℚ) := by
      rw [← w9LsuppL_eq_div l' hl'2le, hLlist]
      have he : ((2 * 100000000 - 1 : ℕ) : ℚ) / (100000000 : ℚ)
          = 2 - 1 / (100000000 : ℚ) := by norm_num
      rw [he]
      exact hLgt
    have h2 := (div_lt_div_iff₀ (by norm_num : (0 : ℚ) < ((100000000 : ℕ) : ℚ) )
      (by exact_mod_cast hQposN)).mp hℚ1
    calc (2 * 100000000 - 1) * ((l'.map (· - 1)).prod)
        < l'.prod * 100000000 := by exact_mod_cast h2
      _ = 100000000 * l'.prod := Nat.mul_comm _ _
  have hNat2 : (l'.map (fun p => 1 + p + p ^ 2)).prod
      < 2 * (l'.map (fun p => p ^ 2)).prod := by
    have hQposN : 0 < (l'.map (fun p => p ^ 2)).prod := by
      apply List.prod_pos
      intro y hy
      simp only [List.mem_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have := hl'2le x hx
      exact pow_pos (by omega) 2
    have hℚ2 : (((l'.map (fun p => 1 + p + p ^ 2)).prod : ℕ) : ℚ)
        / (((l'.map (fun p => p ^ 2)).prod : ℕ) : ℚ) < 2 := by
      rw [← w9F2prodL_eq_div, hFlist]
      exact hF2lt
    have h2 := (div_lt_div_iff₀ (by exact_mod_cast hQposN)
      (by norm_num : (0 : ℚ) < 1)).mp (show (((l'.map (fun p => 1 + p + p ^ 2)).prod : ℕ) : ℚ)
        / (((l'.map (fun p => p ^ 2)).prod : ℕ) : ℚ) < 2 / 1 by simpa using hℚ2)
    have h2'' : (((l'.map (fun p => 1 + p + p ^ 2)).prod : ℕ) : ℚ)
        < ((2 * (l'.map (fun p => p ^ 2)).prod : ℕ) : ℚ) := by
      push_cast
      push_cast at h2
      linarith
    exact_mod_cast h2''
  have hl'filt : l' ∈ w9Filt12 := by
    unfold w9Filt12
    rw [List.mem_filter]
    exact ⟨hl'mem, by rw [decide_eq_true_eq]; exact ⟨hNat1, hNat2⟩⟩
  rw [w9Filt12_eq] at hl'filt
  have hPFtoList : D.primeFactors = l'.toFinset := by
    ext x
    simp only [List.mem_toFinset, ← Finset.mem_toList]
    exact hl'perm.mem_iff.symm.trans (by simp)
  rw [hPFtoList]
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hl'filt
  rcases hl'filt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

/-! ## 6. F1: deficient-pruned DFS checker (Cap276 `w7DFS` + `prod_lo` prune)

`w7DFS` (Cap276) has no deficient prune: it returns `false` at `D` whenever
some pattern with `prod_sup > 2D/(D+1)` has `Psi' < 2D+47`, even if every such
pattern has `prod_lo ≥ 2` (non-deficient, hence inadmissible). `w9DFS` adds
the `prod_lo` prune of wave6_05 §2 (suffix-lo-min over the remaining primes),
and the leaf accepts `prod_lo ≥ 2` branches. Soundness `w9DFS_sound` is the
`w7DFS_sound` argument plus the lo-prune case. Kernel feasibility of
`decide` over the full range `D ≤ 10^8` is NOT claimed (see §7 timing). -/

def w9FactorLo (p g : ℕ) : ℚ := (w7Geom p g : ℚ) / ((p ^ g : ℕ) : ℚ)

def w9RestLo (primes γ : List ℕ) : ℚ :=
  ((primes.zip γ).map (fun x => w9FactorLo x.1 x.2)).prod

theorem w9RestLo_nil (γ : List ℕ) : w9RestLo [] γ = 1 := by simp [w9RestLo]

theorem w9RestLo_cons (p g : ℕ) (rest γr : List ℕ) :
    w9RestLo (p :: rest) (g :: γr) = w9FactorLo p g * w9RestLo rest γr := by
  simp [w9RestLo, List.zip_cons_cons]

theorem w9FactorLo_nonneg (p g : ℕ) : 0 ≤ w9FactorLo p g := by
  unfold w9FactorLo
  positivity

theorem w9RestLo_nonneg : ∀ (primes γ : List ℕ), 0 ≤ w9RestLo primes γ := by
  intro primes
  induction primes with
  | nil => intro γ; simp [w9RestLo]
  | cons p rest ih =>
    intro γ
    cases γ with
    | nil => simp [w9RestLo]
    | cons g γr =>
      rw [w9RestLo_cons]
      exact mul_nonneg (w9FactorLo_nonneg p g) (ih γr)

theorem w9FactorLo_eq_sentinel {p g : ℕ} (hp : p.Prime) :
    w9FactorLo p g = ((p : ℚ) / ((p : ℚ) - 1)) * (1 - ((p : ℚ) ^ (g + 1))⁻¹) := by
  unfold w9FactorLo
  rw [w7Geom_eq_sigma_pow hp]
  push_cast
  exact w9factor_eq hp

theorem w9FactorLo_mono {p v g : ℕ} (hp : p.Prime) (hvg : v ≤ g) :
    w9FactorLo p v ≤ w9FactorLo p g := by
  rw [w9FactorLo_eq_sentinel hp, w9FactorLo_eq_sentinel hp]
  have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast hp.pos
  have hinv : ((p : ℚ) ^ (g + 1))⁻¹ ≤ ((p : ℚ) ^ (v + 1))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hp1 (by omega))
  have hnn : (0 : ℚ) ≤ (p : ℚ) / ((p : ℚ) - 1) := by
    apply div_nonneg (by positivity)
    have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  have hsub : (1 : ℚ) - ((p : ℚ) ^ (v + 1))⁻¹ ≤ 1 - ((p : ℚ) ^ (g + 1))⁻¹ := by
    linarith [hinv]
  exact mul_le_mul_of_nonneg_left hsub hnn

def w9SufLoNum (D : ℕ) (primes : List ℕ) : ℕ :=
  (primes.map (fun p => w7Geom p (w7Exp p D))).prod

def w9SufLoDen (D : ℕ) (primes : List ℕ) : ℕ :=
  (primes.map (fun p => p ^ (w7Exp p D))).prod

def w9SufLoQ (D : ℕ) (primes : List ℕ) : ℚ :=
  (primes.map (fun p => w9FactorLo p (w7Exp p D))).prod

theorem w9SufLoQ_nonneg (D : ℕ) : ∀ (primes : List ℕ), 0 ≤ w9SufLoQ D primes := by
  intro primes
  induction primes with
  | nil => simp [w9SufLoQ]
  | cons p rest ih =>
    simp only [w9SufLoQ, List.map_cons, List.prod_cons]
    exact mul_nonneg (w9FactorLo_nonneg p _) ih

theorem w9SufLoQ_eq_div (D : ℕ) : ∀ (primes : List ℕ),
    w9SufLoQ D primes = ((w9SufLoNum D primes : ℕ) : ℚ) / ((w9SufLoDen D primes : ℕ) : ℚ) := by
  intro primes
  induction primes with
  | nil => simp [w9SufLoQ, w9SufLoNum, w9SufLoDen]
  | cons p rest ih =>
    have hcons : w9SufLoQ D (p :: rest)
        = w9FactorLo p (w7Exp p D) * w9SufLoQ D rest := by simp [w9SufLoQ]
    rw [hcons, ih]
    simp only [w9SufLoNum, w9SufLoDen, List.map_cons, List.prod_cons]
    unfold w9FactorLo
    push_cast
    rw [div_mul_div_comm]

theorem w9SufLoDen_pos {D : ℕ} : ∀ (primes : List ℕ),
    (∀ p ∈ primes, p.Prime) → 0 < w9SufLoDen D primes := by
  intro primes
  induction primes with
  | nil => intro _; simp [w9SufLoDen]
  | cons p rest ih =>
    intro hprime
    simp only [w9SufLoDen, List.map_cons, List.prod_cons]
    exact Nat.mul_pos (pow_pos (hprime p (by simp)).pos _)
      (ih (fun q hq => hprime q (by simp [hq])))

theorem w9RestLo_ge_suf {D : ℕ} : ∀ (primes γ : List ℕ),
    primes.length = γ.length → (∀ p ∈ primes, p.Prime) →
    (∀ x ∈ primes.zip γ, x.2 ∈ w7Options D x.1) →
    w9SufLoQ D primes ≤ w9RestLo primes γ := by
  intro primes
  induction primes with
  | nil =>
    intro γ _ _ _
    cases γ with
    | nil => simp [w9SufLoQ, w9RestLo]
    | cons g γr => simp at *
  | cons p rest ih =>
    intro γ hlen hprime hopt
    cases γ with
    | nil => simp at hlen
    | cons g γr =>
      have hplen : rest.length = γr.length := by
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        exact hlen
      have hpprime : p.Prime := hprime p (by simp)
      have hrestprime : ∀ q ∈ rest, q.Prime := fun q hq => hprime q (by simp [hq])
      have hgmem : g ∈ w7Options D p := by
        have hmem : (p, g) ∈ (p :: rest).zip (g :: γr) := by simp [List.zip_cons_cons]
        exact hopt (p, g) hmem
      have hge : w7Exp p D ≤ g := by
        unfold w7Options at hgmem
        rw [List.mem_range'] at hgmem
        obtain ⟨i, _, hi⟩ := hgmem
        omega
      have hopt' : ∀ x ∈ rest.zip γr, x.2 ∈ w7Options D x.1 := by
        intro x hx
        apply hopt x
        rw [List.zip_cons_cons]
        exact List.mem_cons_of_mem _ hx
      simp only [w9SufLoQ, List.map_cons, List.prod_cons]
      rw [w9RestLo_cons]
      exact mul_le_mul (w9FactorLo_mono hpprime hge)
        (ih γr hplen hrestprime hopt')
        (w9SufLoQ_nonneg D rest) (w9FactorLo_nonneg p g)

theorem w9prune_imp {loNum loDen sufNum sufDen : ℕ} (hloDen : 0 < loDen)
    (hsufDen : 0 < sufDen)
    (h : 2 * loDen * sufDen ≤ loNum * sufNum) :
    (2 : ℚ) ≤ ((loNum : ℚ) / (loDen : ℚ)) * ((sufNum : ℚ) / (sufDen : ℚ)) := by
  rw [div_mul_div_comm,
    le_div_iff₀ (mul_pos (by exact_mod_cast hloDen) (by exact_mod_cast hsufDen))]
  have h2 : ((2 * loDen * sufDen : ℕ) : ℚ) ≤ ((loNum * sufNum : ℕ) : ℚ) := by
    exact_mod_cast h
  push_cast at h2
  push_cast
  ring_nf at h2 ⊢
  linarith [h2]

/-- The deficient-pruned DFS: `true` iff every pattern either has
`prod_sup ≤ 2D/(D+1)`, or partial `prod_lo` times suffix-lo-min `≥ 2`
(hence non-deficient), or partial divisor sum already `≥ 2D + target`. -/
def w9DFS (D target : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | [], num, den, loNum, loDen, divs =>
      decide (num * (D + 1) ≤ 2 * D * den) || decide (2 * loDen ≤ loNum)
        || decide (2 * D + target ≤ divs.sum)
  | p :: rest, num, den, loNum, loDen, divs =>
      if num * (p :: rest).prod * (D + 1)
          ≤ 2 * D * den * ((p :: rest).map (· - 1)).prod then true
      else if 2 * loDen * w9SufLoDen D (p :: rest)
          ≤ loNum * w9SufLoNum D (p :: rest) then true
      else if 2 * D + target ≤ divs.sum then true
      else (w7Options D p).all (fun g =>
        w9DFS D target rest (num * w7Fnum p g D) (den * w7Fden p g D)
          (loNum * w7Geom p g) (loDen * p ^ g)
          (w7NewDivs D p (min g (w7CapExp p D)) divs))

def w9CheckD (D : ℕ) : Bool := w9DFS D 47 w7P8 1 1 1 1 [1]

theorem w9DFS_nil_eq (D target num den loNum loDen : ℕ) (divs : List ℕ) :
    w9DFS D target [] num den loNum loDen divs
      = (decide (num * (D + 1) ≤ 2 * D * den) || decide (2 * loDen ≤ loNum)
        || decide (2 * D + target ≤ divs.sum)) := rfl

theorem w9DFS_cons_eq (D target p : ℕ) (rest : List ℕ) (num den loNum loDen : ℕ)
    (divs : List ℕ) :
    w9DFS D target (p :: rest) num den loNum loDen divs
      = (if num * (p :: rest).prod * (D + 1)
            ≤ 2 * D * den * ((p :: rest).map (· - 1)).prod then true
        else if 2 * loDen * w9SufLoDen D (p :: rest)
            ≤ loNum * w9SufLoNum D (p :: rest) then true
        else if 2 * D + target ≤ divs.sum then true
        else (w7Options D p).all (fun g =>
          w9DFS D target rest (num * w7Fnum p g D) (den * w7Fden p g D)
            (loNum * w7Geom p g) (loDen * p ^ g)
            (w7NewDivs D p (min g (w7CapExp p D)) divs))) := rfl

/-- **DFS soundness with deficient prune**: if `w9DFS` passes at a partial
state whose suffix product condition (`prod_sup > 2D/(D+1)`) and deficient
condition (`prod_lo < 2`, scaled by the partial lo product) hold for the
completion `γ`, then `Psi'` of the completed pattern is `≥ 2D + target`. -/
theorem w9DFS_sound {D target : ℕ} :
    ∀ (primes γ : List ℕ) (num den loNum loDen : ℕ) (divs : List ℕ) (Npre : ℕ),
      primes.length = γ.length →
      primes.Nodup →
      (∀ p ∈ primes, p.Prime) →
      (∀ q ∈ primes, Npre.Coprime q) →
      Npre ≠ 0 →
      (∀ e ∈ divs, e ∣ Npre ∧ e ≤ D) →
      divs.Nodup →
      0 < num → 0 < den → 0 < loNum → 0 < loDen →
      (∀ x ∈ primes.zip γ, x.2 ∈ w7Options D x.1) →
      (2 * (D : ℚ)) / ((D : ℚ) + 1) < ((num : ℚ) / (den : ℚ)) * w7RestQ D primes γ →
      ((loNum : ℚ) / (loDen : ℚ)) * w9RestLo primes γ < 2 →
      w9DFS D target primes num den loNum loDen divs = true →
      2 * D + target ≤ w7PsiComp D (Npre * w7Nprod D primes γ) := by
  intro primes
  induction primes with
  | nil =>
    intro γ num den loNum loDen divs Npre hlen _hnd _hprime _hcop hNpre0 hdivs hnddivs
      hnum hden _hloNum hloDen _hopt hprod hdef hDFS
    cases γ with
    | cons g γr => simp at hlen
    | nil =>
      rw [w9DFS_nil_eq] at hDFS
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hDFS
      rw [w7RestQ_nil, mul_one] at hprod
      rw [w9RestLo_nil, mul_one] at hdef
      rw [w7Nprod_nil, mul_one]
      rcases hDFS with (hb | hb) | hb
      · exfalso
        have hble := w7bound_le_thr (primes := ([] : List ℕ)) hden (fun p hp => by simp at hp)
          (by simpa using hb)
        simp at hble
        linarith [hprod, hble]
      · exfalso
        have h2 : (2 : ℚ) ≤ (loNum : ℚ) / (loDen : ℚ) := by
          rw [le_div_iff₀ (by exact_mod_cast hloDen)]
          have h3 : ((2 * loDen : ℕ) : ℚ) ≤ (loNum : ℚ) := by exact_mod_cast hb
          push_cast at h3
          linarith [h3]
        linarith [hdef, h2]
      · refine le_trans hb ?_
        apply w7sum_le_psiComp hNpre0 hnddivs
        intro e he
        obtain ⟨h1, h2⟩ := hdivs e he
        exact ⟨h1, h2⟩
  | cons p rest ih =>
    intro γ num den loNum loDen divs Npre hlen hnd hprime hcop hNpre0 hdivs hnddivs
      hnum hden hloNum hloDen hopt hprod hdef hDFS
    cases γ with
    | nil => simp at hlen
    | cons g γr =>
      have hplen : rest.length = γr.length := by
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        exact hlen
      have hpprime : p.Prime := hprime p (by simp)
      have hrestprime : ∀ q ∈ rest, q.Prime := fun q hq => hprime q (by simp [hq])
      have hpnmem : p ∉ rest := (List.nodup_cons.mp hnd).1
      have hndrest : rest.Nodup := (List.nodup_cons.mp hnd).2
      rw [w9DFS_cons_eq] at hDFS
      by_cases hb1 : num * (p :: rest).prod * (D + 1)
          ≤ 2 * D * den * (((p :: rest).map (· - 1)).prod)
      · rw [if_pos hb1] at hDFS
        exfalso
        have hble := w7bound_le_thr hden hprime hb1
        have hrestle := w7RestQ_le_sufQ D (p :: rest) (g :: γr)
          (by simp [hplen]) hprime
        have hnn : (0 : ℚ) ≤ (num : ℚ) / (den : ℚ) :=
          div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hle2 := mul_le_mul_of_nonneg_left hrestle hnn
        linarith [hprod, hble, hle2]
      · rw [if_neg hb1] at hDFS
        by_cases hb2 : 2 * loDen * w9SufLoDen D (p :: rest)
            ≤ loNum * w9SufLoNum D (p :: rest)
        · rw [if_pos hb2] at hDFS
          exfalso
          have hsufDenpos : 0 < w9SufLoDen D (p :: rest) :=
            w9SufLoDen_pos (p :: rest) hprime
          have hge2 : (2 : ℚ) ≤ ((loNum : ℚ) / (loDen : ℚ)) * w9SufLoQ D (p :: rest) := by
            rw [w9SufLoQ_eq_div]
            exact w9prune_imp hloDen hsufDenpos hb2
          have hrestge := w9RestLo_ge_suf (p :: rest) (g :: γr)
            (by simp [hplen]) hprime hopt
          have hnn : (0 : ℚ) ≤ (loNum : ℚ) / (loDen : ℚ) :=
            div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          have hle2 := mul_le_mul_of_nonneg_left hrestge hnn
          linarith [hdef, hge2, hle2]
        · rw [if_neg hb2] at hDFS
          by_cases hb3 : 2 * D + target ≤ divs.sum
          · rw [if_pos hb3] at hDFS
            refine le_trans hb3 ?_
            apply w7sum_le_psiComp (mul_ne_zero hNpre0
              (w7Nprod_pos D (p :: rest) (g :: γr)
                (fun q hq => (hprime q hq).pos)).ne') hnddivs
            intro e he
            obtain ⟨h1, h2⟩ := hdivs e he
            exact ⟨dvd_trans h1 (dvd_mul_right Npre _), h2⟩
          · rw [if_neg hb3] at hDFS
            have hgmem : g ∈ w7Options D p := by
              have hmem : (p, g) ∈ (p :: rest).zip (g :: γr) := by
                simp [List.zip_cons_cons]
              exact hopt (p, g) hmem
            have hchild := (List.all_eq_true.mp hDFS) g hgmem
            have hcop' : ∀ q ∈ rest, (Npre * p ^ (min g (w7CapExp p D))).Coprime q := by
              intro q hq
              apply Nat.Coprime.mul_left
              · exact hcop q (by simp [hq])
              · have hqprime : q.Prime := hrestprime q hq
                have hpq : p.Coprime q := (Nat.coprime_primes hpprime hqprime).mpr
                  (fun h => hpnmem (h ▸ hq))
                exact hpq.pow_left _
            have hdivs' : ∀ e ∈ w7NewDivs D p (min g (w7CapExp p D)) divs,
                e ∣ Npre * p ^ (min g (w7CapExp p D)) ∧ e ≤ D := by
              intro e he
              unfold w7NewDivs at he
              simp only [List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_range,
                decide_eq_true_eq] at he
              obtain ⟨e0, he0, hmem, hle⟩ := he
              obtain ⟨i, hi, rfl⟩ := hmem
              obtain ⟨h1, _h2⟩ := hdivs e0 he0
              exact ⟨mul_dvd_mul h1 (pow_dvd_pow p (by omega)), hle⟩
            have hnotdvd : ∀ e ∈ divs, ¬ p ∣ e := by
              intro e he hpdvde
              obtain ⟨h1, _h2⟩ := hdivs e he
              have hpN : p ∣ Npre := dvd_trans hpdvde h1
              have hcop_p : Npre.Coprime p := hcop p (by simp)
              have hp1 : p = 1 := Nat.Coprime.eq_one_of_dvd hcop_p.symm hpN
              have := hpprime.two_le
              omega
            have hnddivs' : (w7NewDivs D p (min g (w7CapExp p D)) divs).Nodup :=
              w7nodup_newDivs hpprime hnddivs hnotdvd
            have hopt' : ∀ x ∈ rest.zip γr, x.2 ∈ w7Options D x.1 := by
              intro x hx
              apply hopt x
              rw [List.zip_cons_cons]
              exact List.mem_cons_of_mem _ hx
            have hprod' : (2 * (D : ℚ)) / ((D : ℚ) + 1)
                < (((num * w7Fnum p g D : ℕ) : ℚ) / ((den * w7Fden p g D : ℕ) : ℚ))
                  * w7RestQ D rest γr := by
              have hprod2 : (2 * (D : ℚ)) / ((D : ℚ) + 1)
                  < ((num : ℚ) / (den : ℚ)) * (w7FactorQ p g D * w7RestQ D rest γr) := by
                rwa [w7RestQ_cons] at hprod
              have hdenQ : ((den : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hden.ne'
              have hfdenQ : ((w7Fden p g D : ℕ) : ℚ) ≠ 0 := by
                exact_mod_cast (w7Fden_pos hpprime.two_le g D).ne'
              have hfeq : (((num * w7Fnum p g D : ℕ) : ℚ) / ((den * w7Fden p g D : ℕ) : ℚ))
                    * w7RestQ D rest γr
                  = ((num : ℚ) / (den : ℚ)) * (w7FactorQ p g D * w7RestQ D rest γr) := by
                unfold w7FactorQ
                push_cast
                field_simp
              rwa [hfeq]
            have hdef' : (((loNum * w7Geom p g : ℕ) : ℚ) / ((loDen * p ^ g : ℕ) : ℚ))
                  * w9RestLo rest γr < 2 := by
              have hdef2 : ((loNum : ℚ) / (loDen : ℚ))
                  * (w9FactorLo p g * w9RestLo rest γr) < 2 := by
                rwa [w9RestLo_cons] at hdef
              have hdenQ : ((loDen : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hloDen.ne'
              have hfdenQ : (((p ^ g : ℕ)) : ℚ) ≠ 0 := by
                exact_mod_cast (pow_ne_zero g hpprime.ne_zero)
              have hfeq : (((loNum * w7Geom p g : ℕ) : ℚ) / ((loDen * p ^ g : ℕ) : ℚ))
                    * w9RestLo rest γr
                  = ((loNum : ℚ) / (loDen : ℚ)) * (w9FactorLo p g * w9RestLo rest γr) := by
                unfold w9FactorLo
                push_cast
                field_simp
              rwa [hfeq]
            have hres := ih γr (num * w7Fnum p g D) (den * w7Fden p g D)
              (loNum * w7Geom p g) (loDen * p ^ g)
              (w7NewDivs D p (min g (w7CapExp p D)) divs)
              (Npre * p ^ (min g (w7CapExp p D)))
              hplen hndrest hrestprime
              hcop' (mul_ne_zero hNpre0 (pow_ne_zero _ hpprime.ne_zero))
              hdivs' hnddivs'
              (Nat.mul_pos hnum (w7Fnum_pos hpprime g D))
              (Nat.mul_pos hden (w7Fden_pos hpprime.two_le g D))
              (Nat.mul_pos hloNum (w7Geom_pos p g))
              (Nat.mul_pos hloDen (pow_pos hpprime.pos g))
              hopt' hprod' hdef' hchild
            rw [w7Nprod_cons]
            rw [mul_assoc] at hres
            exact hres

theorem w9RestLo_gamma_eq {M D : ℕ} :
    w9RestLo w7P8 (w7P8.map (w7Gamma M D))
      = ∏ p ∈ w7P8.toFinset, w9FactorLo p (w7Gamma M D p) := by
  unfold w9RestLo
  have hzip : ((w7P8.zip (w7P8.map (w7Gamma M D))).map
        (fun x => w9FactorLo x.1 x.2))
      = w7P8.map (fun p => w9FactorLo p (w7Gamma M D p)) := by
    rw [w7zip_map, List.map_map]
    rfl
  rw [hzip, ← List.prod_toFinset _ w7P8_nodup]

theorem w9FactorLo_eq_sigma {p g : ℕ} (hp : p.Prime) :
    w9FactorLo p g = (sigma (p ^ g) : ℚ) / ((p ^ g : ℕ) : ℚ) := by
  unfold w9FactorLo
  rw [w7Geom_eq_sigma_pow hp]

theorem w9Gamma_le_factorization (M D p : ℕ) :
    w7Gamma M D p ≤ M.factorization p := by
  unfold w7Gamma
  by_cases h : M.factorization p < w7CapExp p D
  · rw [if_pos h]
  · rw [if_neg h]
    exact le_of_not_gt h

theorem w9CapExp_pos_of_le {p D : ℕ} (hp : p.Prime) (h : p ≤ D) :
    1 ≤ w7CapExp p D := by
  rw [w7CapExp_eq_log hp.two_le]
  exact Nat.log_pos hp.one_lt h

theorem w9Gamma_eq_zero {M D p : ℕ} (hfact : M.factorization p = 0)
    (hK : 1 ≤ w7CapExp p D) : w7Gamma M D p = 0 := by
  unfold w7Gamma
  rw [if_pos (by omega)]
  exact hfact

theorem w9FactorLo_zero (p : ℕ) : w9FactorLo p 0 = 1 := by
  simp [w9FactorLo, w7Geom]

/-- The `prod_lo` of the capped pattern of `M` at `D` is at most `I(M)`
(the deficient transfer: `prod_lo(β) ≤ I(M) < 2` admissibility side). -/
theorem w9RestLo_gamma_le {M D : ℕ} (hM : M ≠ 0) (hodd : Odd M)
    (hpmax : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ 23)
    (h47 : 47 < D) :
    w9RestLo w7P8 (w7P8.map (w7Gamma M D)) ≤ I M := by
  rw [w9RestLo_gamma_eq]
  have hsubPF : M.primeFactors ⊆ w7P8.toFinset := by
    intro p hp
    obtain ⟨hpprime, hpdvd, -⟩ := Nat.mem_primeFactors.mp hp
    exact List.mem_toFinset.mpr (w7mem_P8 hodd hpmax hpprime hpdvd)
  have hprod_eq : (∏ p ∈ M.primeFactors, w9FactorLo p (w7Gamma M D p))
      = ∏ p ∈ w7P8.toFinset, w9FactorLo p (w7Gamma M D p) := by
    apply Finset.prod_subset hsubPF
    intro p hpP8 hpPF
    have hfact0 : M.factorization p = 0 := by
      by_contra hne
      apply hpPF
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr hne
    have hpP8list : p ∈ w7P8 := List.mem_toFinset.mp hpP8
    have hpprime : p.Prime := w7P8_prime p hpP8list
    have hp23 : p ≤ 23 := by
      simp only [w7P8, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
        at hpP8list
      rcases hpP8list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hK : 1 ≤ w7CapExp p D :=
      w9CapExp_pos_of_le hpprime (by omega)
    rw [w9Gamma_eq_zero hfact0 hK, w9FactorLo_zero]
  rw [← hprod_eq]
  calc (∏ p ∈ M.primeFactors, w9FactorLo p (w7Gamma M D p))
      ≤ ∏ p ∈ M.primeFactors,
          (sigma (p ^ M.factorization p) : ℚ) / ((p : ℚ) ^ M.factorization p) := by
        apply Finset.prod_le_prod
        · intro p _
          exact w9FactorLo_nonneg p _
        · intro p hp
          have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
          have hmono := w9FactorLo_mono hpprime (w9Gamma_le_factorization M D p)
          rw [w9FactorLo_eq_sigma hpprime, w9FactorLo_eq_sigma hpprime] at hmono
          push_cast at hmono
          rw [w9FactorLo_eq_sigma hpprime]
          push_cast
          exact hmono
    _ = I M := (w508_I_eq_prod hM).symm

/-- **F1_of_checker**: if the deficient-pruned DFS checker passes at every
deficient 23-smooth `D ∈ (47, 10^8]`, then `w8F1` (M-form) holds. The
remaining F1 debt is exactly the kernel evaluation of `w9CheckD` on those
`D` (1843 deficient values by wave6_05 §2), plus the σ≥2D cases which are
excluded here by the `sigma D < 2D` hypothesis (from `I(M) < 2`). -/
theorem w9F1_of_w9Check
    (hcheck : ∀ D : ℕ, 47 < D → D ≤ 100000000 → Odd D →
      (∀ p : ℕ, p.Prime → p ∣ D → p ≤ 23) → sigma D < 2 * D → w9CheckD D = true) :
    w8F1 := by
  intro M D q hM hodd hpmax hD hDle h47 hDq hIlo hIhi
  have hDpos : 0 < D := by omega
  have hD0 : D ≠ 0 := Nat.ne_of_gt hDpos
  have hprodGt : (2 * (D : ℚ)) / ((D : ℚ) + 1)
      < ((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)
        * w7RestQ D w7P8 (w7P8.map (w7Gamma M D)) := by
    have hthr := w508_twoD_div_lt_prod_relFactor hM hDq hIlo
    have hle := w7relProd_le_restQ hodd hpmax (M := M) (D := D)
    simp only [Nat.cast_one, div_one, one_mul]
    linarith [hthr, hle]
  have hdef : ((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)
      * w9RestLo w7P8 (w7P8.map (w7Gamma M D)) < 2 := by
    have hle := w9RestLo_gamma_le hM hodd hpmax h47
    simp only [Nat.cast_one, div_one, one_mul]
    linarith [hle, hIhi]
  have hcheckD : w9CheckD D = true :=
    hcheck D h47 hDle (Odd.of_dvd_nat hodd hD)
      (fun p hp hdvd => hpmax p hp (dvd_trans hdvd hD))
      (w8_sigma_lt_twoD hM hD hDpos hIhi)
  have hsound := w9DFS_sound (D := D) (target := 47) w7P8 (w7P8.map (w7Gamma M D))
    1 1 1 1 [1] 1 (by simp) w7P8_nodup w7P8_prime
    (fun q _ => by simp) one_ne_zero
    (fun e he => by
      simp only [List.mem_singleton] at he
      subst he
      exact ⟨one_dvd 1, hDpos⟩)
    (by simp) one_pos one_pos one_pos one_pos
    (w7zip_align (fun p hpP8 => w7Gamma_mem_options hM hD0 hD (w7P8_prime p hpP8)))
    hprodGt hdef hcheckD
  rw [one_mul, w7Nprod_gamma_eq hM hodd hpmax,
    w7PsiComp_eq (w508Capped_ne_zero hM), ← w508_Psi_eq_capped hM] at hsound
  have hz : ((2 * D + 47 : ℕ) : ℤ) ≤ (Psi M (D + 1) : ℤ) := by exact_mod_cast hsound
  unfold slack
  push_cast at hz
  linarith

/-! ## 7. Checker timing prototype (small bound; scaling reported honestly) -/

def w9CheckAllB (B : ℕ) : Bool :=
  (List.range (B + 1)).all (fun D =>
    if decide (47 < D ∧ D % 2 = 1 ∧ w7Strip w7P8 D = 1 ∧ w7SigmaComp D < 2 * D)
    then w9CheckD D else true)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6400000 in
theorem w9CheckAll_500 : w9CheckAllB 500 = true := by decide

end Erdos470
