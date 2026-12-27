import Erdos470.Rmax71
import Erdos470.Cap276
import Erdos470.RmaxLift
import Erdos470.Fringe
import Mathlib.Tactic

/-! Wave-8 W8-H: (Rmax71) cap-trichotomy assembly.

Conditional formalization of wave6_05_Rmax71.md structure:
`D ≤ 276` by integrated Cap276 (`w7_slack71_of_le_276`);
`276 < D ≤ 10^8` by finite hypothesis **F1** (`w8F1`, DFS §2);
`D > 10^8` split lift/residual/exceptional:
- lift (`∃ p ∣ D, d_p < 12p`): integrated `w508_Psi_ge_twoD_add_47_lift`
  reduces to a base-cofactor inequality at `d_p ≤ 276`, packaged as
  named hypothesis `w8LiftHyp` (enumeration §3: failures only `D ≤ 2205`);
- residual (`∀ p ∣ D, 12p ≤ d_p`): step-cost algebra (mu0 = 41/20,
  Delta-split at 1962, discreteness, exceptional-step phi/h deficit
  forms) proved here from named step-cost hypothesis `w8StepCostHyp`
  (wave4 Lemma 4 + mu case logic §5-6, not yet Lean at divisor level);
- `Delta = 1` (`sigma D + 1 = 2D`): excluded for `D > 10^8` by named
  finite hypothesis **F2** (`w8F2`, 12-support recursion §4.1).

ZERO sorry, no native_decide. Namespace Erdos470, names w8*. -/

namespace Erdos470

/-! ## 0. Threshold-47 slack and cofactor notation -/

/-- Slack71 at threshold 47: `Psi - 2D - 47 = w508SlackC (-47)`. -/
def w8Slack71 (M D : ℕ) : ℤ := w508SlackC (-47) M D

theorem w8Slack71_eq (M D : ℕ) : w8Slack71 M D = slack M D - 71 := by
  unfold w8Slack71 w508SlackC slack; ring

theorem w8Slack71_nonneg_iff {M D : ℕ} : 0 ≤ w8Slack71 M D ↔ 71 ≤ slack M D := by
  rw [w8Slack71_eq]; constructor <;> intro h <;> linarith

/-- `2D + 47 ≤ Psi` (in ℤ) from `71 ≤ slack`. -/
theorem w8_Psi_ge_of_slack71 {M D : ℕ} (h : 71 ≤ slack M D) :
    2 * (D : ℤ) + 47 ≤ (Psi M (D + 1) : ℤ) := by
  unfold slack at h; linarith

/-- `sigma D < 2D` from `I(D) ≤ I(M) < 2` (`I_divisor_le`, Fringe). -/
theorem w8_sigma_lt_twoD {M D : ℕ} (hM : M ≠ 0) (hD : D ∣ M) (hD0 : 0 < D)
    (hIhi : I M < 2) : sigma D < 2 * D := by
  have hle : I D ≤ I M := I_divisor_le hD0 (Nat.pos_of_ne_zero hM) hD
  have hlt : I D < 2 := lt_of_le_of_lt hle hIhi
  have hDq : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD0
  unfold I at hlt
  rw [div_lt_iff₀ hDq] at hlt
  exact_mod_cast hlt

/-- Cofactor `d_p = D / p^(v_p(D))`. -/
def w8Cofactor (D p : ℕ) : ℕ := D / p ^ D.factorization p

/-- Lift case: `∃ p ∣ D` prime with `d_p < 12p`. -/
def w8LiftCase (D : ℕ) : Prop :=
  ∃ p, p.Prime ∧ p ∣ D ∧ w8Cofactor D p < 12 * p

/-- Residual case: `∀ p ∣ D` prime, `12p ≤ d_p`. -/
def w8ResidualCase (D : ℕ) : Prop :=
  ∀ p, p.Prime → p ∣ D → 12 * p ≤ w8Cofactor D p

theorem w8_lift_or_residual (D : ℕ) : w8LiftCase D ∨ w8ResidualCase D := by
  by_cases h : w8LiftCase D
  · exact Or.inl h
  · refine Or.inr fun p hp hdvd => ?_
    by_contra hlt
    exact h ⟨p, hp, hdvd, Nat.lt_of_not_ge hlt⟩

/-- Deficiency defect `Delta = 2D - sigma(D)` (so `Delta = -delta`). -/
def w8Delta (D : ℕ) : ℤ := 2 * (D : ℤ) - (sigma D : ℤ)

/-- Elementary decomposition at a prime: `M = A p^a`, `D = d p^i` with
`A = w8Cofactor M p`, `d = w8Cofactor D p`, `p ∤ A`, `i ≤ a` (for `D ∣ M`). -/
theorem w8_decomp {M D p : ℕ} (hM : M ≠ 0) (hD0 : D ≠ 0) (hp : p.Prime)
    (hDM : D ∣ M) :
    ∃ A a d i, A ≠ 0 ∧ ¬ p ∣ A ∧ M = A * p ^ a ∧ D = d * p ^ i ∧ i ≤ a ∧
      d = w8Cofactor D p ∧ A = w8Cofactor M p := by
  have hpowM : p ^ M.factorization p ∣ M :=
    (hp.pow_dvd_iff_le_factorization hM).mpr (le_refl _)
  have hpowD : p ^ D.factorization p ∣ D :=
    (hp.pow_dvd_iff_le_factorization hD0).mpr (le_refl _)
  have hmulM : w8Cofactor M p * p ^ M.factorization p = M :=
    Nat.div_mul_cancel hpowM
  have hmulD : w8Cofactor D p * p ^ D.factorization p = D :=
    Nat.div_mul_cancel hpowD
  refine ⟨w8Cofactor M p, M.factorization p, w8Cofactor D p, D.factorization p,
    ?_, ?_, hmulM.symm, hmulD.symm, ?_, rfl, rfl⟩
  · intro hA; rw [hA] at hmulM; simp at hmulM; exact hM hmulM.symm
  · intro hpA
    obtain ⟨k, hk⟩ := hpA
    have h1 : p ^ (M.factorization p + 1) ∣ M := by
      refine ⟨k, ?_⟩
      calc M = w8Cofactor M p * p ^ M.factorization p := hmulM.symm
        _ = (p * k) * p ^ M.factorization p := by rw [hk]
        _ = p ^ (M.factorization p + 1) * k := by rw [pow_succ]; ring
    have h2 := (hp.pow_dvd_iff_le_factorization hM).mp h1
    omega
  · exact (Nat.factorization_le_iff_dvd hD0 hM).mpr hDM p

/-! ## 1. Algebraic step-cost lemmas in ℚ (mu = c / (D x), wave6_05 §4) -/

/-- `mu := c/(D*x) ≥ m` gives the step inequality `m*D*x ≤ c` (in ℚ). -/
theorem w8_le_of_mu_le {D x c m : ℚ} (hDx : 0 < D * x) (hμ : m ≤ c / (D * x)) :
    m * D * x ≤ c := by
  have h := (le_div_iff₀ hDx).mp hμ
  calc m * D * x = m * (D * x) := by ring
    _ ≤ c := h

/-- Aggregation in ℚ: per-step `mu ≥ m` gives `m*D*Σx ≤ Σc`. -/
theorem w8_stepcost_Q_sum {ι : Type*} (T : Finset ι) (x c : ι → ℚ) {D m : ℚ}
    (hmu : ∀ i ∈ T, m * D * x i ≤ c i) :
    m * D * (∑ i ∈ T, x i) ≤ ∑ i ∈ T, c i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum hmu

/-- Exceptional new-3 step-0 cost: `c = 3(sigma - D)`, `x = 1/3`, hence
`mu = c/(D*x) = 9(I - 1)` in ℚ (wave6_05 §4, wave4 §5). -/
theorem w8_mu_exceptional_eq {D σ : ℚ} (hD : D ≠ 0) :
    (3 * (σ - D)) / (D * (1 / 3)) = 9 * ((σ / D) - 1) := by
  field_simp; ring

/-- Exceptional step has `mu ≥ 2` iff `I ≥ 11/9` (integrated w508 form). -/
theorem w8_mu_exceptional_ge_two {I : ℚ} (hI : 11 / 9 ≤ I) : 2 ≤ 9 * (I - 1) :=
  w508_mu_new3_ge_two_iff.mpr hI

/-- Large-Delta algebra at mu0 = 41/20 (ℚ form of `w606_delta_large`). -/
theorem w8_delta_large_Q {Δ : ℚ} (hΔ : 1962 ≤ Δ) :
    0 ≤ (41 / 20) * (Δ - 2) / 2 - Δ - 47 := by linarith

/-- Small-Delta discreteness in ℚ (wave6_05 §4.4): a step with
`x*c ≥ 2/3`, `c ≤ C ≤ 2007` and `(41/20)*D*x ≤ C` at `D > 10^8` is
impossible, since `(41/20)*10^8*(2/3) > 2008^2` (`w606_delta_small`). -/
theorem w8_discreteness_Q {D x c C : ℚ} (hD : (100000000 : ℚ) < D) (hc : 0 < c)
    (hcC : c ≤ C) (hC : C ≤ 2007) (hx : (2 / 3 : ℚ) ≤ x * c)
    (hstep : (41 / 20) * D * x ≤ C) : False := by
  have hDpos : (0 : ℚ) < D := by linarith
  have hCnn : (0 : ℚ) ≤ C := le_trans hc.le hcC
  have hnn : (0 : ℚ) ≤ (41 / 20) * D := by positivity
  have h1 : (41 / 20) * D * (2 / 3) ≤ (41 / 20) * D * (x * c) :=
    mul_le_mul_of_nonneg_left hx hnn
  have h2 : (41 / 20) * D * x * c ≤ C * c :=
    mul_le_mul_of_nonneg_right hstep hc.le
  have h3 : C * c ≤ (2007 : ℚ) * 2007 :=
    mul_le_mul hC (le_trans hcC hC) hc.le (by norm_num)
  have h4 : (41 / 20) * (100000000 : ℚ) * (2 / 3) < (41 / 20) * D * (2 / 3) := by
    have hpos : (0 : ℚ) < (41 / 20) * (2 / 3) := by norm_num
    calc (41 / 20) * (100000000 : ℚ) * (2 / 3)
        = (100000000 : ℚ) * ((41 / 20) * (2 / 3)) := by ring
      _ < D * ((41 / 20) * (2 / 3)) := mul_lt_mul_of_pos_right hD hpos
      _ = (41 / 20) * D * (2 / 3) := by ring
  have h5 := w606_delta_small
  nlinarith [h1, h2, h3, h4, h5]

/-- Small-Delta discreteness in ℝ (for the residual assembly,
`C < Δ + 47 ≤ 2009` in the small-Delta branch). -/
theorem w8_discreteness_R {D x c C : ℝ} (hD : (100000000 : ℝ) < D) (hc : 0 < c)
    (hcC : c ≤ C) (hC : C < 2009) (hx : (2 / 3 : ℝ) ≤ x * c)
    (hstep : (41 / 20) * D * x ≤ C) : False := by
  have hDpos : (0 : ℝ) < D := by linarith
  have hCnn : (0 : ℝ) ≤ C := le_trans hc.le hcC
  have hnn : (0 : ℝ) ≤ (41 / 20) * D := by positivity
  have h1 : (41 / 20) * D * (2 / 3) ≤ (41 / 20) * D * (x * c) :=
    mul_le_mul_of_nonneg_left hx hnn
  have h2 : (41 / 20) * D * x * c ≤ C * c :=
    mul_le_mul_of_nonneg_right hstep hc.le
  have h3 : C * c < (2009 : ℝ) * 2009 := by
    calc C * c ≤ C * C := mul_le_mul_of_nonneg_left hcC hCnn
      _ < 2009 * 2009 := by
          have hprod : (0 : ℝ) < (2009 - C) * (2009 + C) :=
            mul_pos (sub_pos.mpr hC) (by linarith)
          nlinarith [hprod]
  have h4 : (41 / 20) * (100000000 : ℝ) * (2 / 3) < (41 / 20) * D * (2 / 3) := by
    have hpos : (0 : ℝ) < (41 / 20) * (2 / 3) := by norm_num
    calc (41 / 20) * (100000000 : ℝ) * (2 / 3)
        = (100000000 : ℝ) * ((41 / 20) * (2 / 3)) := by ring
      _ < D * ((41 / 20) * (2 / 3)) := mul_lt_mul_of_pos_right hD hpos
      _ = (41 / 20) * D * (2 / 3) := by ring
  have h5 : (2009 : ℝ) ^ 2 < (41 / 20) * (100000000 : ℝ) * (2 / 3) := by norm_num
  nlinarith [h1, h2, h3, h4, h5]

/-! ## 2. Quantitative phi/h endpoints and exceptional-step deficit algebra -/

/-- `2D log rho ≥ 2D log(2/I) - 2` where `rho = (2/I)/(1+1/D)`. -/
theorem w8_twoD_log_ge {D I : ℝ} (hD : 0 < D) :
    2 * D * Real.log (2 / I) - 2
      ≤ 2 * D * (Real.log (2 / I) - Real.log (1 + 1 / D)) := by
  have h1 : Real.log (1 + 1 / D) ≤ 1 / D :=
    w508_log_one_add_le (by have := one_div_pos.mpr hD; linarith)
  have h2 : 2 * D * (1 / D) = 2 := by field_simp
  have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * D by linarith)
  linarith [h3, h2]

/-- `(12/5)D log rho ≥ (12/5)D log(2/I) - 12/5`. -/
theorem w8_twoD_log_ge12 {D I : ℝ} (hD : 0 < D) :
    (12 / 5) * D * Real.log (2 / I) - 12 / 5
      ≤ (12 / 5) * D * (Real.log (2 / I) - Real.log (1 + 1 / D)) := by
  have h1 : Real.log (1 + 1 / D) ≤ 1 / D :=
    w508_log_one_add_le (by have := one_div_pos.mpr hD; linarith)
  have h2 : (12 / 5) * D * (1 / D) = 12 / 5 := by field_simp
  have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (12 / 5) * D by linarith)
  linarith [h3, h2]

/-- Quantitative phi monotonicity: `I ≥ 57/50 ⇒ phi(I) ≥ 16/1000`
(endpoint `w606_phi57_quant`, monotonicity as in `w508_phi_pos_of_ge`). -/
theorem w8_phi_ge_quant {I : ℝ} (hI : 57 / 50 ≤ I) :
    (16 / 1000 : ℝ) ≤ 4 * I - 17 / 3 + 2 * Real.log (2 / I) := by
  have hmono : StrictMonoOn (fun J : ℝ => 4 * J + (-17 / 3) + 2 * Real.log (2 / J))
      (Set.Ici (57 / 50)) := by
    apply w508_strictMonoOn_affine_log (convex_Ici _)
    · intro x hx; simp only [Set.mem_Ici] at hx; linarith
    · intro x hx
      rw [interior_Ici] at hx
      have hx57 : (57 / 50 : ℝ) < x := Set.mem_Ioi.mp hx
      have hx0 : (0 : ℝ) < x := by linarith
      have hlt : (2 : ℝ) / x < 4 := by
        rw [div_lt_iff₀ hx0]; linarith
      have he : (2 : ℝ) * x⁻¹ = 2 / x := by rw [div_eq_mul_inv]
      rw [he]; linarith
  have hle := hmono.monotoneOn (show (57 / 50 : ℝ) ∈ Set.Ici (57 / 50) by simp)
    (show I ∈ Set.Ici (57 / 50) by simp; exact hI) hI
  have hpos := w606_phi57_quant
  linarith

/-- Quantitative h monotonicity: `Imin ≤ I ⇒ h(I) ≥ 38/1000`
(endpoint `w606_hImin_quant`, monotonicity as in `w508_h_pos_of_ge_Imin`). -/
theorem w8_h_ge_quant {I : ℝ} (hI : (w508Imin : ℝ) ≤ I) :
    (38 / 1000 : ℝ) ≤ 4 * I - 29 / 5 + (12 / 5) * Real.log (2 / I) := by
  have hmono : StrictMonoOn (fun J : ℝ => 4 * J + (-29 / 5) + (12 / 5) * Real.log (2 / J))
      (Set.Ici (w508Imin : ℝ)) := by
    apply w508_strictMonoOn_affine_log (convex_Ici _)
    · intro x hx; simp only [Set.mem_Ici] at hx
      have hImin35R : (3 / 5 : ℝ) < (w508Imin : ℝ) := by norm_num [w508Imin]
      linarith
    · intro x hx
      rw [interior_Ici] at hx
      have hxI : (w508Imin : ℝ) < x := Set.mem_Ioi.mp hx
      have hImin35R : (3 / 5 : ℝ) < (w508Imin : ℝ) := by norm_num [w508Imin]
      have hx0 : (0 : ℝ) < x := by linarith
      have hlt : (12 / 5 : ℝ) / x < 4 := by
        rw [div_lt_iff₀ hx0]; linarith
      have he : (12 / 5 : ℝ) * x⁻¹ = (12 / 5) / x := by rw [div_eq_mul_inv]; ring
      rw [he]; linarith
  have hle := hmono.monotoneOn (show (w508Imin : ℝ) ∈ Set.Ici (w508Imin : ℝ) by simp)
    (show I ∈ Set.Ici (w508Imin : ℝ) by simp; exact hI) hI
  have hpos := w606_hImin_quant
  linarith

/-- Exceptional step taken, large-`I` subcase (wave6_05 §4.3):
deficit form `C ≥ 2D log rho + D(3I - 11/3)` gives slack71 ≥ 0 at `D > 10^8`
via `phi(I) ≥ 16/1000` (`slack71def ≥ D*phi(I) - 49`). -/
theorem w8_exceptional_large {D I C : ℝ} (hD : (100000000 : ℝ) < D)
    (hI57 : 57 / 50 ≤ I)
    (hdef : 2 * D * (Real.log (2 / I) - Real.log (1 + 1 / D)) + D * (3 * I - 11 / 3) ≤ C) :
    0 ≤ C - D * (2 - I) - 47 := by
  have hDpos : (0 : ℝ) < D := by linarith
  have hlog := w8_twoD_log_ge hDpos (I := I)
  have hphi := w8_phi_ge_quant hI57
  have hphiD := mul_le_mul_of_nonneg_left hphi hDpos.le
  have h49 : (49 : ℝ) < D * (16 / 1000) := by
    have h16 : (0 : ℝ) < 16 / 1000 := by norm_num
    have hlt := mul_lt_mul_of_pos_right hD h16
    have h8 := w606_phi_at_1e8
    linarith [hlt, h8]
  linarith [hdef, hlog, hphiD, h49]

/-- Exceptional step taken, small-`I` subcase (wave6_05 §4.3):
deficit form `C ≥ (12/5)D log rho - (4/5)D + 3D(I-1)` gives slack71 ≥ 0
at `D > 10^8` via `h(I) ≥ 38/1000` for `I ≥ Imin`
(`slack71def ≥ D*h(I) - 247/5`). -/
theorem w8_exceptional_small {D I C : ℝ} (hD : (100000000 : ℝ) < D)
    (hImin : (w508Imin : ℝ) ≤ I)
    (hdef : (12 / 5) * D * (Real.log (2 / I) - Real.log (1 + 1 / D))
      - (4 / 5) * D + 3 * D * (I - 1) ≤ C) :
    0 ≤ C - D * (2 - I) - 47 := by
  have hDpos : (0 : ℝ) < D := by linarith
  have hlog := w8_twoD_log_ge12 hDpos (I := I)
  have hh := w8_h_ge_quant hImin
  have hhD := mul_le_mul_of_nonneg_left hh hDpos.le
  have h38 : (247 / 5 : ℝ) < D * (38 / 1000) := by
    have hpos : (0 : ℝ) < 38 / 1000 := by norm_num
    have hlt := mul_lt_mul_of_pos_right hD hpos
    linarith [hlt]
  linarith [hdef, hlog, hhD, h38]

/-! ## 3. Residual step-cost assembly (y3 = 0, mu0 = 41/20, Delta-split) -/

/-- Residual conclusion from abstract step data (wave6_05 §4.4):
`C ≥ Sigma c`, `Sigma log(1+x) ≥ log rho`, `mu_i ≥ 41/20`, one step with
`x_i c_i ≥ 2/3`, `Delta = D(2-I)`. Large Delta by `w606_delta_large`;
small Delta by discreteness (`w8_discreteness_R`). -/
theorem w8_residual_of_stepdata {ι : Type*} {D I C Δ : ℝ}
    (T : Finset ι) (x c : ι → ℝ)
    (hD : (100000000 : ℝ) < D) (hI : 0 < I) (hΔeq : Δ = D * (2 - I))
    (hx1 : ∀ i ∈ T, -1 < x i) (hcnn : ∀ i ∈ T, 0 ≤ c i)
    (hmu : ∀ i ∈ T, (41 / 20) * D * x i ≤ c i)
    (hlogsum : Real.log (2 / I) - Real.log (1 + 1 / D)
      ≤ ∑ i ∈ T, Real.log (1 + x i))
    (hsumc : (∑ i ∈ T, c i) ≤ C)
    (hstep : ∃ i ∈ T, (2 / 3 : ℝ) ≤ x i * c i) :
    0 ≤ C - Δ - 47 := by
  have hDpos : (0 : ℝ) < D := by linarith
  have hsumx : Real.log (2 / I) - Real.log (1 + 1 / D) ≤ ∑ i ∈ T, x i :=
    le_trans hlogsum (Finset.sum_le_sum fun i hi => w508_log_one_add_le (hx1 i hi))
  have h1 : (41 / 20) * D * (∑ i ∈ T, x i) ≤ ∑ i ∈ T, c i := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hmu
  have h2 : (41 / 20) * D * (Real.log (2 / I) - Real.log (1 + 1 / D))
      ≤ (41 / 20) * D * (∑ i ∈ T, x i) :=
    mul_le_mul_of_nonneg_left hsumx (by positivity)
  by_cases hΔ : 1962 ≤ Δ
  · have h3 : Δ - 2 ≤ 2 * D * (Real.log (2 / I) - Real.log (1 + 1 / D)) := by
      rw [hΔeq]; exact w508_twoD_log_rho_ge hI hDpos
    have hlarge := w606_delta_large hΔ
    linarith [h1, h2, h3, hsumc, hlarge]
  · push Not at hΔ
    by_cases hgoal : 0 ≤ C - Δ - 47
    · exact hgoal
    · exfalso
      push Not at hgoal
      obtain ⟨i, hi, hxi⟩ := hstep
      have hciC : c i ≤ C :=
        le_trans (Finset.single_le_sum hcnn hi) hsumc
      have hcpos : 0 < c i := by
        rcases (hcnn i hi).eq_or_lt with h0 | hpos
        · rw [← h0] at hxi; simp at hxi; linarith
        · exact hpos
      have hClt : C < 2009 := by linarith [hgoal, hΔ]
      exact w8_discreteness_R hD hcpos hciC hClt hxi (le_trans (hmu i hi) hciC)

/-! ## 4. Named hypotheses (finite debt + step-cost divisor-level logic) -/

/-- **F1**: `D ≤ 10^8` deficient-relaxed DFS outcome (wave6_05 §2,
`wave6_05_probe.py`: 1843 deficient 23-smooth `D`, 0 bad). In M-form:
admissible-shaped `M` gives `71 ≤ slack M D` for `47 < D ≤ 10^8`.
The decidable D/beta-pattern form is stated in wave8_08_trichotomy.md. -/
def w8F1 : Prop := ∀ {M D q : ℕ}, M ≠ 0 → Odd M →
  (∀ p : ℕ, p.Prime → p ∣ M → p ≤ 23) → D ∣ M → D ≤ 100000000 → 47 < D →
  D < q → 2 * (q : ℚ) / ((q : ℚ) + 1) < I M → I M < 2 → 71 ≤ slack M D

/-- **F2**: no `sigma(D) = 2D - 1` with `D > 10^8`, odd, 23-smooth
(wave6_05 §4.1: square support reduction to 12 supports, distinguished-prime
recursion, 0 solutions). -/
def w8F2 : Prop := ∀ {D : ℕ}, 100000000 < D → Odd D →
  (∀ p : ℕ, p.Prime → p ∣ D → p ≤ 23) → sigma D + 1 = 2 * D → False

/-- **Lift base** (wave6_05 §3 cap-276 lift enumeration: all A/B/C-branch
failures have `D ≤ 2205`, only 27 D-values): in the lift case at `D > 10^8`,
the cofactor base inequality `Psi_{A}(d) ≥ 2d + 47` holds for
`A = w8Cofactor M p`, `d = w8Cofactor D p` at some lift prime `p`.
**⚠ AUDIT 2026-12-27: DEPRECATED — FALSE (proved in-tree, F1F2 S1: M=D=3^18 refutation). Live replacement: w9LiftHypCorr (F1F2.lean). Theorems through this Prop are vacuous.**
Combined with integrated `w508_Psi_ge_twoD_add_47_lift` (C = -47 lift). -/
def w8LiftHyp : Prop := ∀ {M D : ℕ}, M ≠ 0 → D ∣ M → 0 < D →
  100000000 < D → w8LiftCase D →
  ∃ p, p.Prime ∧ p ∣ D ∧ w8Cofactor D p < 12 * p ∧
    2 * ((w8Cofactor D p : ℕ) : ℤ) + 47
      ≤ (Psi (w8Cofactor M p) (w8Cofactor D p + 1) : ℤ)

/-- **StepCost** (wave4_03 §3 Lemma 4 + §5-6 mu case logic, at `D > 10^8`,
residual case, `Delta ≥ 2`): the reached-pattern cost decomposes over
exponent-increment steps `(x_i, c_i)` with `mu_i = c_i/(D x_i) ≥ 41/20`
(case (i), exceptional new-3 step not taken), or the exceptional step is
taken and the deficit forms of §4.3 hold (cases (ii) `I ≥ 57/50`,
(iii) `I ≥ Imin`). The algebraic consequences are proved in §2-3 above;
the divisor-level Lemma 4 (`Sigma c ≤ Psi - sigma`) and the per-step
**⚠ AUDIT 2026-12-27: DEPRECATED — FALSE (proved in-tree, F1F2 S2: generic M=D refutation). Live replacement: w9StepCostHypCorr (F1F2.lean). Theorems through this Prop are vacuous.**
`mu ≥ 41/20` / `mu ≥ 12/5` case bounds remain named debt. -/
def w8StepCostHyp : Prop := ∀ {M D : ℕ}, M ≠ 0 → D ∣ M →
  100000000 < D → w8ResidualCase D → sigma D + 2 ≤ 2 * D →
  (∃ (T : Finset ℕ) (x c : ℕ → ℝ),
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
  ∨ ((w508Imin : ℝ) ≤ ((I D : ℚ) : ℝ) ∧
      (12 / 5) * (D : ℝ) * (Real.log (2 / ((I D : ℚ) : ℝ)) - Real.log (1 + 1 / (D : ℝ)))
        - (4 / 5) * (D : ℝ) + 3 * (D : ℝ) * (((I D : ℚ) : ℝ) - 1)
        ≤ (Psi M (D + 1) : ℝ) - (sigma D : ℝ))

/-! ## 5. Lift case via integrated general-C lift at C = -47 -/

theorem w8_lift_of_liftHyp (hLift : w8LiftHyp) {M D : ℕ} (hM : M ≠ 0)
    (hD : D ∣ M) (hD0 : 0 < D) (hDgt : 100000000 < D) (hl : w8LiftCase D) :
    71 ≤ slack M D := by
  obtain ⟨p, hp, _hpD, _hdlt, hbase⟩ := hLift hM hD hD0 hDgt hl
  obtain ⟨A, a, d, i, hA, hpA, hMeq, hDeq, hia, hdEq, hAEq⟩ :=
    w8_decomp hM (Nat.ne_of_gt hD0) hp hD
  rw [← hdEq, ← hAEq] at hbase
  have h := w508_Psi_ge_twoD_add_47_lift hA hp hpA hia hbase
  rw [hMeq, hDeq]
  unfold slack
  linarith [h]

/-! ## 6. Residual case from StepCost -/

theorem w8_slack71_of_real {M D : ℕ} {C Δ : ℝ}
    (hC : C = (Psi M (D + 1) : ℝ) - (sigma D : ℝ))
    (hΔ : Δ = 2 * (D : ℝ) - (sigma D : ℝ))
    (h : 0 ≤ C - Δ - 47) : 71 ≤ slack M D := by
  rw [hC, hΔ] at h
  have hR : ((71 : ℤ) : ℝ) ≤ ((slack M D : ℤ) : ℝ) := by
    unfold slack; push_cast; linarith [h]
  exact_mod_cast hR

theorem w8_residual_of_stepcost (hStep : w8StepCostHyp) {M D : ℕ}
    (hM : M ≠ 0) (hD : D ∣ M) (hD0 : 0 < D) (hDgt : 100000000 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) :
    71 ≤ slack M D := by
  have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
  have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDposR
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
  rcases hStep hM hD hDgt hres hσ2 with hdata | hlarge | hsmall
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

/-! ## 7. Trichotomy, cap+step-cost assembly, and discharge theorem -/

/-- Cap-trichotomy at `D > 276`: a 71-failure is in the lift case or the
residual case, and in either case `sigma(D) < 2D` (from `I(M) < 2`). -/
theorem w8_trichotomy {M D : ℕ} (hM : M ≠ 0) (hD : D ∣ M) (hD0 : 0 < D)
    (hIhi : I M < 2) (_hgt276 : 276 < D) (_hfail : ¬ 71 ≤ slack M D) :
    (w8LiftCase D ∧ sigma D < 2 * D) ∨ (w8ResidualCase D ∧ sigma D < 2 * D) := by
  have hσ := w8_sigma_lt_twoD hM hD hD0 hIhi
  rcases w8_lift_or_residual D with h | h
  · exact Or.inl ⟨h, hσ⟩
  · exact Or.inr ⟨h, hσ⟩

/-- First-failure doubling gap at threshold 71 (integrated `w606` form). -/
theorem w8_first_failure_gap {M D' D : ℕ} (h : ConsecutiveDivisors M D' D)
    (hprev : 71 ≤ slack M D') (hfail : slack M D < 71) :
    2 * (D' : ℤ) < (D : ℤ) ∧ slack M D' < (D : ℤ) - 2 * (D' : ℤ) + 71 :=
  w606_gap_of_slack71_fail h hprev hfail

/-- **(1) rmax71 of cap and step-cost**: `D ≤ 276` by integrated Cap276
(`w7_slack71_of_le_276`); `D > 10^8` by lift (integrated C=-47 lift +
`w8LiftHyp`) / residual (`w8StepCostHyp` algebra) / `Delta = 1` excluded
by F2. Conclusion `71 ≤ slack M D`, i.e. `Psi'_M(D) ≥ 2D + 47`. -/
theorem w8_rmax71_of_cap_and_stepcost (hLift : w8LiftHyp)
    (hStep : w8StepCostHyp) (hF2 : w8F2) {M D q : ℕ} (hM : M ≠ 0)
    (hodd : Odd M) (hpmax : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ 23)
    (hD : D ∣ M) (h47 : 47 < D) (hDq : D < q)
    (hIlo : 2 * (q : ℚ) / ((q : ℚ) + 1) < I M) (hIhi : I M < 2)
    (hRange : D ≤ 276 ∨ 100000000 < D) :
    71 ≤ slack M D := by
  rcases hRange with h276 | hbig
  · exact w7_slack71_of_le_276 hM hodd hpmax hD h276 h47 hDq hIlo
  · have hD0 : 0 < D := by omega
    have hσ := w8_sigma_lt_twoD hM hD hD0 hIhi
    rcases w8_lift_or_residual D with hl | hr
    · exact w8_lift_of_liftHyp hLift hM hD hD0 hbig hl
    · by_cases hΔ2 : sigma D + 2 ≤ 2 * D
      · exact w8_residual_of_stepcost hStep hM hD hD0 hbig hr hΔ2
      · exfalso
        have hσeq : sigma D + 1 = 2 * D := by omega
        exact hF2 hbig (Odd.of_dvd_nat hodd hD)
          (fun p hp hd => hpmax p hp (dvd_trans hd hD)) hσeq

/-- **(2) Discharge modulo F1 + F2 + lift-base + step-cost**:
Cap276 (`D ≤ 276`, integrated) + F1 (`276 < D ≤ 10^8`) +
lift/StepCost/F2 (`D > 10^8`) gives `71 ≤ slack M D` for all `47 < D < q`. -/
theorem w8_rmax71_of_finite_checks (hF1 : w8F1) (hF2 : w8F2)
    (hLift : w8LiftHyp) (hStep : w8StepCostHyp) {M D q : ℕ} (hM : M ≠ 0)
    (hodd : Odd M) (hpmax : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ 23)
    (hD : D ∣ M) (h47 : 47 < D) (hDq : D < q)
    (hIlo : 2 * (q : ℚ) / ((q : ℚ) + 1) < I M) (hIhi : I M < 2) :
    71 ≤ slack M D := by
  by_cases hle : D ≤ 100000000
  · by_cases h276 : D ≤ 276
    · exact w7_slack71_of_le_276 hM hodd hpmax hD h276 h47 hDq hIlo
    · exact hF1 hM hodd hpmax hD hle h47 hDq hIlo hIhi
  · push Not at hle
    exact w8_rmax71_of_cap_and_stepcost hLift hStep hF2 hM hodd hpmax hD
      h47 hDq hIlo hIhi (Or.inr hle)

/-- Alias: the full conditional (Rmax71) discharge statement. -/
theorem w8_Rmax71_forall (hF1 : w8F1) (hF2 : w8F2)
    (hLift : w8LiftHyp) (hStep : w8StepCostHyp) {M D q : ℕ} (hM : M ≠ 0)
    (hodd : Odd M) (hpmax : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ 23)
    (hD : D ∣ M) (h47 : 47 < D) (hDq : D < q)
    (hIlo : 2 * (q : ℚ) / ((q : ℚ) + 1) < I M) (hIhi : I M < 2) :
    71 ≤ slack M D :=
  w8_rmax71_of_finite_checks hF1 hF2 hLift hStep hM hodd hpmax hD h47 hDq
    hIlo hIhi

/-- `Psi'_M(D) ≥ 2D + 47` form of the discharge theorem (ℕ form). -/
theorem w8_Psi_ge_twoD_add_47 (hF1 : w8F1) (hF2 : w8F2)
    (hLift : w8LiftHyp) (hStep : w8StepCostHyp) {M D q : ℕ} (hM : M ≠ 0)
    (hodd : Odd M) (hpmax : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ 23)
    (hD : D ∣ M) (h47 : 47 < D) (hDq : D < q)
    (hIlo : 2 * (q : ℚ) / ((q : ℚ) + 1) < I M) (hIhi : I M < 2) :
    2 * D + 47 ≤ Psi M (D + 1) := by
  have h := w8_rmax71_of_finite_checks hF1 hF2 hLift hStep hM hodd hpmax hD
    h47 hDq hIlo hIhi
  have hz := w8_Psi_ge_of_slack71 h
  exact_mod_cast hz

end Erdos470
