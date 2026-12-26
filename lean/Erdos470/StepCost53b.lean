import Erdos470.StepCost53
import Erdos470.FitExcAlt
import Erdos470.FitExc
import Erdos470.Lifting
import Erdos470.Trichotomy
import Mathlib.Tactic

/-!
# Wave-16 W16-A (H2 Phase 3): remaining `w15ResidualDecomp` components

Closing the decomposition from integrated `StepCost53.lean` (`w15ResidualDecomp`):
* StepData assembly at thr53/51 (adapted from wave14_04 `w14_residual_of_stepdata_all`
  etc.): `w16_slack77/75_of_stepdata` — StepData existence itself remains the named
  sub-Prop `w16StepDataExistence` (wave4 Lemma-4 core); per-prime μ/Δ-split/Padé
  numeric certificates are integrated (`w807_mu_q*`, `w807_delta_split_a/b`,
  `w807_disc_a/b`, `w606_*_quant`) and rechecked by `norm_num` in the wrappers.
* `Δ≤0`: reduces to the window sub-Prop `w16DeltaWindow` via
  `w15_Psi_ge_sigma` (integrated): `σ(D) ≥ 2D+53/51 ⟹ slack ≥ 77/75` proved here.
* `Δ=1`: reduces to square exclusion `w16Delta1SquareExclusion` via integrated
  parity lemma `w15_delta1_even_factorization`.
* Mid `276<D≤10^8`: checker Props `w16MidCheckerA/B` (tuple form at cap 10^8,
  exact `w12_check`-style Ψ′ form, residual antecedent) defined exactly;
  soundness proved (`w16_mid_slack77/75_of_checker`: capped transfer at 10^8 +
  `slack_mul_prime`/`slack_qe_eq` split). Evaluation NOT run (directive).
* Exact-sum lift clause remains named `w16ExactSumLift`.

Headline: `w16_w8FitExc` modulo exactly
`w16ExactSumLift ∧ w16MidCheckerA ∧ w16MidCheckerB ∧ w16StepDataExistence ∧
 w16Delta1SquareExclusion ∧ w16DeltaWindow`.
No `sorry`, no `native_decide`, no enumeration run.
-/

namespace Erdos470

open Finset

set_option maxRecDepth 8192

/-! ## 1. StepData (mirror of `w14StepData`, wave4 Lemma-4 core form) -/

def w16StepData (N D : ℕ) : Prop :=
  (∃ (T : Finset ℕ) (x c : ℕ → ℝ),
      (∀ i ∈ T, -1 < x i) ∧ (∀ i ∈ T, 0 ≤ c i) ∧
      (∀ i ∈ T, (41 / 20) * (D : ℝ) * x i ≤ c i) ∧
      Real.log (2 / ((I D : ℚ) : ℝ)) - Real.log (1 + 1 / (D : ℝ))
        ≤ ∑ i ∈ T, Real.log (1 + x i) ∧
      (∑ i ∈ T, c i) ≤ (Psi N (D + 1) : ℝ) - (sigma D : ℝ) ∧
      (∃ i ∈ T, (2 / 3 : ℝ) ≤ x i * c i))
  ∨ ((57 / 50 : ℝ) ≤ ((I D : ℚ) : ℝ) ∧
      2 * (D : ℝ) * (Real.log (2 / ((I D : ℚ) : ℝ)) - Real.log (1 + 1 / (D : ℝ)))
        + (D : ℝ) * (3 * ((I D : ℚ) : ℝ) - 11 / 3)
        ≤ (Psi N (D + 1) : ℝ) - (sigma D : ℝ))
  ∨ ((w508Imin : ℝ) ≤ ((I D : ℚ) : ℝ) ∧
      (12 / 5) * (D : ℝ) * (Real.log (2 / ((I D : ℚ) : ℝ)) - Real.log (1 + 1 / (D : ℝ)))
        - (4 / 5) * (D : ℝ) + 3 * (D : ℝ) * (((I D : ℚ) : ℝ) - 1)
        ≤ (Psi N (D + 1) : ℝ) - (sigma D : ℝ))

/-- Discreteness at general `K, Δ0` (adapted from `w14_discreteness_gen`). -/
theorem w16_discreteness_gen {D x c C K Δ0 : ℝ} (hD : (100000000 : ℝ) < D)
    (hc : 0 < c) (hcC : c ≤ C) (hC : C < Δ0 + K) (hx : (2 / 3 : ℝ) ≤ x * c)
    (hstep : (41 / 20) * D * x ≤ C)
    (hbar : (Δ0 + K) ^ 2 ≤ (41 / 20) * (100000000 : ℝ) * (2 / 3)) : False := by
  have hDpos : (0 : ℝ) < D := by linarith
  have hCnn : (0 : ℝ) ≤ C := le_trans hc.le hcC
  have hnn : (0 : ℝ) ≤ (41 / 20) * D := by positivity
  have h1 : (41 / 20) * D * (2 / 3) ≤ (41 / 20) * D * (x * c) :=
    mul_le_mul_of_nonneg_left hx hnn
  have h2 : (41 / 20) * D * x * c ≤ C * c :=
    mul_le_mul_of_nonneg_right hstep hc.le
  have hΔK : (0 : ℝ) < Δ0 + K := lt_of_le_of_lt hCnn hC
  have h3 : C * c < (Δ0 + K) * (Δ0 + K) := by
    calc C * c ≤ C * C := mul_le_mul_of_nonneg_left hcC hCnn
      _ < (Δ0 + K) * (Δ0 + K) := by
          have hprod : (0 : ℝ) < (Δ0 + K - C) * (Δ0 + K + C) :=
            mul_pos (sub_pos.mpr hC) (by linarith)
          nlinarith [hprod]
  have h4 : (41 / 20) * (100000000 : ℝ) * (2 / 3) < (41 / 20) * D * (2 / 3) := by
    have hpos : (0 : ℝ) < (41 / 20) * (2 / 3) := by norm_num
    calc (41 / 20) * (100000000 : ℝ) * (2 / 3)
        = (100000000 : ℝ) * ((41 / 20) * (2 / 3)) := by ring
      _ < D * ((41 / 20) * (2 / 3)) := mul_lt_mul_of_pos_right hD hpos
      _ = (41 / 20) * D * (2 / 3) := by ring
  nlinarith [h1, h2, h3, h4, hbar]

/-- Residual conclusion from step data (adapted from `w14_residual_of_stepdata_gen`). -/
theorem w16_residual_of_stepdata_gen {ι : Type*} {D I C Δ K Δ0 : ℝ}
    (T : Finset ι) (x c : ι → ℝ)
    (hD : (100000000 : ℝ) < D) (hI : 0 < I) (hΔeq : Δ = D * (2 - I))
    (hlargeAlg : 0 ≤ (41 / 20) * (Δ0 - 2) / 2 - Δ0 - K)
    (hbar : (Δ0 + K) ^ 2 ≤ (41 / 20) * (100000000 : ℝ) * (2 / 3))
    (hx1 : ∀ i ∈ T, -1 < x i) (hcnn : ∀ i ∈ T, 0 ≤ c i)
    (hmu : ∀ i ∈ T, (41 / 20) * D * x i ≤ c i)
    (hlogsum : Real.log (2 / I) - Real.log (1 + 1 / D)
      ≤ ∑ i ∈ T, Real.log (1 + x i))
    (hsumc : (∑ i ∈ T, c i) ≤ C)
    (hstep : ∃ i ∈ T, (2 / 3 : ℝ) ≤ x i * c i) :
    0 ≤ C - Δ - K := by
  have hDpos : (0 : ℝ) < D := by linarith
  have hsumx : Real.log (2 / I) - Real.log (1 + 1 / D) ≤ ∑ i ∈ T, x i :=
    le_trans hlogsum (Finset.sum_le_sum fun i hi => w508_log_one_add_le (hx1 i hi))
  have h1 : (41 / 20) * D * (∑ i ∈ T, x i) ≤ ∑ i ∈ T, c i := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hmu
  have h2 : (41 / 20) * D * (Real.log (2 / I) - Real.log (1 + 1 / D))
      ≤ (41 / 20) * D * (∑ i ∈ T, x i) :=
    mul_le_mul_of_nonneg_left hsumx (by positivity)
  by_cases hΔ : Δ0 ≤ Δ
  · have h3 : Δ - 2 ≤ 2 * D * (Real.log (2 / I) - Real.log (1 + 1 / D)) := by
      rw [hΔeq]; exact w508_twoD_log_rho_ge hI hDpos
    have hlarge : 0 ≤ (41 / 20) * (Δ - 2) / 2 - Δ - K := by linarith
    linarith [h1, h2, h3, hsumc, hlarge]
  · push Not at hΔ
    by_cases hgoal : 0 ≤ C - Δ - K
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
      have hClt : C < Δ0 + K := by linarith [hgoal, hΔ]
      exact w16_discreteness_gen hD hcpos hciC hClt hxi (le_trans (hmu i hi) hciC) hbar

/-- Exceptional large-`I` step (adapted from `w14_exceptional_large_gen`). -/
theorem w16_exceptional_large_gen {D I C K : ℝ} (hD : (100000000 : ℝ) < D)
    (hI57 : 57 / 50 ≤ I) (hKD : K + 2 < (100000000 : ℝ) * (16 / 1000))
    (hdef : 2 * D * (Real.log (2 / I) - Real.log (1 + 1 / D)) + D * (3 * I - 11 / 3) ≤ C) :
    0 ≤ C - D * (2 - I) - K := by
  have hDpos : (0 : ℝ) < D := by linarith
  have hlog := w8_twoD_log_ge hDpos (I := I)
  have hphi := w8_phi_ge_quant hI57
  have hphiD := mul_le_mul_of_nonneg_left hphi hDpos.le
  have h49 : K + 2 < D * (16 / 1000) := by
    have h16 : (0 : ℝ) < 16 / 1000 := by norm_num
    have hlt := mul_lt_mul_of_pos_right hD h16
    linarith [hlt, hKD]
  linarith [hdef, hlog, hphiD, h49]

/-- Exceptional small-`I` step (adapted from `w14_exceptional_small_gen`). -/
theorem w16_exceptional_small_gen {D I C K : ℝ} (hD : (100000000 : ℝ) < D)
    (hImin : (w508Imin : ℝ) ≤ I) (hKD : K + 12 / 5 < (100000000 : ℝ) * (38 / 1000))
    (hdef : (12 / 5) * D * (Real.log (2 / I) - Real.log (1 + 1 / D))
      - (4 / 5) * D + 3 * D * (I - 1) ≤ C) :
    0 ≤ C - D * (2 - I) - K := by
  have hDpos : (0 : ℝ) < D := by linarith
  have hlog := w8_twoD_log_ge12 hDpos (I := I)
  have hh := w8_h_ge_quant hImin
  have hhD := mul_le_mul_of_nonneg_left hh hDpos.le
  have h38 : K + 12 / 5 < D * (38 / 1000) := by
    have hpos : (0 : ℝ) < 38 / 1000 := by norm_num
    have hlt := mul_lt_mul_of_pos_right hD hpos
    linarith [hlt, hKD]
  linarith [hdef, hlog, hhD, h38]

/-- StepData ⟹ slack at `D > 10^8` (adapted from `w14_residual_of_stepdata_all`). -/
theorem w16_residual_of_stepdata_all {N D : ℕ} {K Δ0 : ℝ} {s : ℤ}
    (hconv : (0 : ℝ) ≤ (Psi N (D + 1) : ℝ) - (sigma D : ℝ)
        - (2 * (D : ℝ) - (sigma D : ℝ)) - K → s ≤ slack N D)
    (hlargeAlg : 0 ≤ (41 / 20) * (Δ0 - 2) / 2 - Δ0 - K)
    (hbar : (Δ0 + K) ^ 2 ≤ (41 / 20) * (100000000 : ℝ) * (2 / 3))
    (hKDlarge : K + 2 < (100000000 : ℝ) * (16 / 1000))
    (hKDsmall : K + 12 / 5 < (100000000 : ℝ) * (38 / 1000))
    (hN : N ≠ 0) (hD : D ∣ N) (hD0 : 0 < D) (hDgt : 100000000 < D)
    (hσ2 : sigma D + 2 ≤ 2 * D) (hdata : w16StepData N D) :
    s ≤ slack N D := by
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
  rcases hdata with hdata | hlarge | hsmall
  · obtain ⟨T, x, c, hx1, hcnn, hmu, hlogsum, hsumc, hstep⟩ := hdata
    have hresR := w16_residual_of_stepdata_gen (D := (D : ℝ)) (I := ((I D : ℚ) : ℝ))
      (C := (Psi N (D + 1) : ℝ) - (sigma D : ℝ))
      (Δ := 2 * (D : ℝ) - (sigma D : ℝ)) (K := K) (Δ0 := Δ0) T x c hDgtR hIpos hΔeq
      hlargeAlg hbar hx1 hcnn hmu hlogsum hsumc hstep
    exact hconv hresR
  · obtain ⟨hI57, hdef⟩ := hlarge
    have hresR := w16_exceptional_large_gen hDgtR hI57 hKDlarge hdef
    rw [← hΔeq] at hresR
    exact hconv hresR
  · obtain ⟨hImin, hdef⟩ := hsmall
    have hresR := w16_exceptional_small_gen hDgtR hImin hKDsmall hdef
    rw [← hΔeq] at hresR
    exact hconv hresR

/-- μ certificate at `q=37` (integrated `w807_mu_q37`). -/
theorem w16_mu_q37 : (41 / 20 : ℚ) ≤ 37 / 17 := w807_mu_q37

/-- Numeric certificates at `(K,Δ0)=(53,2202)` by `norm_num`, then assembly. -/
theorem w16_slack77_of_stepdata {N D : ℕ} (hN : N ≠ 0) (hDN : D ∣ N) (hD0 : 0 < D)
    (hDgt : 100000000 < D) (hσ2 : sigma D + 2 ≤ 2 * D) (hdata : w16StepData N D) :
    (77 : ℤ) ≤ slack N D := by
  refine w16_residual_of_stepdata_all (K := (53 : ℝ)) (Δ0 := (2202 : ℝ))
    (s := (77 : ℤ)) ?_ ?_ ?_ ?_ ?_ hN hDN hD0 hDgt hσ2 hdata
  · intro h
    have hR : ((77 : ℤ) : ℝ) ≤ ((slack N D : ℤ) : ℝ) := by
      unfold slack; push_cast; push_cast at h; linarith [h]
    exact_mod_cast hR
  · norm_num
  · norm_num
  · norm_num
  · norm_num

/-- Numeric certificates at `(K,Δ0)=(51,2122)` by `norm_num`, then assembly. -/
theorem w16_slack75_of_stepdata {N D : ℕ} (hN : N ≠ 0) (hDN : D ∣ N) (hD0 : 0 < D)
    (hDgt : 100000000 < D) (hσ2 : sigma D + 2 ≤ 2 * D) (hdata : w16StepData N D) :
    (75 : ℤ) ≤ slack N D := by
  refine w16_residual_of_stepdata_all (K := (51 : ℝ)) (Δ0 := (2122 : ℝ))
    (s := (75 : ℤ)) ?_ ?_ ?_ ?_ ?_ hN hDN hD0 hDgt hσ2 hdata
  · intro h
    have hR : ((75 : ℤ) : ℝ) ≤ ((slack N D : ℤ) : ℝ) := by
      unfold slack; push_cast; push_cast at h; linarith [h]
    exact_mod_cast hR
  · norm_num
  · norm_num
  · norm_num
  · norm_num

/-! ## 2. Δ≤0: full bound outside the window; window sub-Prop -/

/-- `σ(D) ≥ 2D+K` (with `K=53/51`) gives `slack ≥ K+24 = 77/75`, via
`Ψ'_N(D) ≥ σ(D)` (integrated `w15_Psi_ge_sigma`/`w15_slack_ge_sigma_sub`). -/
theorem w16_slack_ge_of_sigma_ge {N D K : ℕ} (hN : N ≠ 0) (hD0 : 0 < D) (hDN : D ∣ N)
    (h : 2 * D + K ≤ sigma D) : (K : ℤ) + 24 ≤ slack N D := by
  have h1 := w15_slack_ge_sigma_sub hN hD0 hDN
  have h2 : ((2 * D + K : ℕ) : ℤ) ≤ ((sigma D : ℕ) : ℤ) := by exact_mod_cast h
  push_cast at h2
  linarith

/-- Remaining `Δ≤0` window: `2D ≤ σ(D) ≤ 2D+52` (βa) / `≤2D+50` (βb). -/
def w16DeltaWindow : Prop :=
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaA M →
    ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D →
      2 * D ≤ sigma D → sigma D ≤ 2 * D + 52 → (77 : ℤ) ≤ slack (M * q) D) ∧
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaB M →
    ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D →
      2 * D ≤ sigma D → sigma D ≤ 2 * D + 50 → (75 : ℤ) ≤ slack (M * q) D)

/-! ## 3. Δ=1: square-exclusion sub-Prop -/

/-- Remaining `Δ=1` exclusion: no residual proper divisor `D>10^8` of a β
pattern has `σ(D)+1=2D` and all exponents even (the latter is forced by
integrated `w15_delta1_even_factorization`). -/
def w16Delta1SquareExclusion : Prop :=
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaA M →
    ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D →
      sigma D + 1 = 2 * D → (∀ p : ℕ, Even (D.factorization p)) → False) ∧
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaB M →
    ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D →
      sigma D + 1 = 2 * D → (∀ p : ℕ, Even (D.factorization p)) → False)

/-! ## 4. Mid clause: checker Props (not evaluated) + soundness -/

theorem w16_capped_support_subset {M K : ℕ} (hodd : Odd M)
    (hpmax : w606PmaxLE23 M) :
    (w508CappedFactorization M K).support ⊆ w7P8.toFinset := by
  intro p hp
  rw [Finsupp.mem_support_iff] at hp
  have hα : M.factorization p ≠ 0 := by
    intro h0
    apply hp
    rw [w508CappedFactorization_apply, h0]
    simp
  have hpM : p ∈ M.primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr hα
  obtain ⟨hpprime, hpdvd, -⟩ := Nat.mem_primeFactors.mp hpM
  exact List.mem_toFinset.mpr
    (w7mem_P8 hodd (fun q hq hd => hpmax q hq hd) hpprime hpdvd)

/-- `Ψ'_M(y) = Ψ'` of the `K`-capped pattern for `y ≤ K` (generic `K`). -/
theorem w16_Psi_eq_capped {M y K : ℕ} (hM : M ≠ 0) (hy : y ≤ K) :
    Psi M (y + 1) = Psi (w508Capped M K) (y + 1) := by
  rw [Psi_eq_sum_filter M y, Psi_eq_sum_filter (w508Capped M K) y]
  have hcap0 : w508Capped M K ≠ 0 := w508Capped_ne_zero hM
  have hset : M.divisors.filter (fun e => e ≤ y)
      = (w508Capped M K).divisors.filter (fun e => e ≤ y) := by
    ext e
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨heM, -⟩, heD⟩
      have he0 : 0 < e := Nat.pos_of_dvd_of_pos heM (Nat.pos_of_ne_zero hM)
      exact ⟨⟨w508_dvd_capped_of_dvd_le hM he0 heM (le_trans heD hy), hcap0⟩, heD⟩
    · rintro ⟨⟨heCap, -⟩, heD⟩
      exact ⟨⟨dvd_trans heCap (w508Capped_dvd M K), hM⟩, heD⟩
  rw [hset]

/-- βa `10^8`-capped pattern is a tuple in the checker ranges. -/
theorem w16_capped_tuple_betaA {M : ℕ} (hM : M ≠ 0) (hodd : Odd M)
    (hpmax : w606PmaxLE23 M) (hβ : w8BetaA M) :
    ∃ a b c d : ℕ, a ∈ List.range' 1 9 ∧ b ∈ List.range' 1 7 ∧
      c ∈ List.range' 1 7 ∧ d ∈ List.range' 1 6 ∧
      w508Capped M 100000000 = 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d := by
  obtain ⟨hv3, hv5, hv7, hv11, hv13, hv17, hv19, hv23⟩ := w12_betaA_exps hβ
  have hprod := Finsupp.prod_of_support_subset (w508CappedFactorization M 100000000)
    (w16_capped_support_subset hodd hpmax) (fun p e => p ^ e) (fun i _ => by simp)
  have hlog3 : w508CapExp 3 100000000 = 16 := by decide
  have hlog7 : w508CapExp 7 100000000 = 9 := by decide
  have hlog11 : w508CapExp 11 100000000 = 7 := by decide
  have hlog13 : w508CapExp 13 100000000 = 7 := by decide
  have hlog17 : w508CapExp 17 100000000 = 6 := by decide
  have he3 : min (M.factorization 3) (w508CapExp 3 100000000) = 1 := by
    simp [hv3, hlog3]
  have he5 : min (M.factorization 5) (w508CapExp 5 100000000) = 0 := by
    simp [hv5]
  have he7 : min (M.factorization 7) (w508CapExp 7 100000000) =
      min (M.factorization 7) 9 := by rw [hlog7]
  have he11 : min (M.factorization 11) (w508CapExp 11 100000000) =
      min (M.factorization 11) 7 := by rw [hlog11]
  have he13 : min (M.factorization 13) (w508CapExp 13 100000000) =
      min (M.factorization 13) 7 := by rw [hlog13]
  have he17 : min (M.factorization 17) (w508CapExp 17 100000000) =
      min (M.factorization 17) 6 := by rw [hlog17]
  have he19 : min (M.factorization 19) (w508CapExp 19 100000000) = 0 := by
    simp [hv19]
  have he23 : min (M.factorization 23) (w508CapExp 23 100000000) = 0 := by
    simp [hv23]
  refine ⟨min (M.factorization 7) 9, min (M.factorization 11) 7,
    min (M.factorization 13) 7, min (M.factorization 17) 6, ?_, ?_, ?_, ?_, ?_⟩
  · exact List.mem_range'.mpr ⟨min (M.factorization 7) 9 - 1, by omega, by omega⟩
  · exact List.mem_range'.mpr ⟨min (M.factorization 11) 7 - 1, by omega, by omega⟩
  · exact List.mem_range'.mpr ⟨min (M.factorization 13) 7 - 1, by omega, by omega⟩
  · exact List.mem_range'.mpr ⟨min (M.factorization 17) 6 - 1, by omega, by omega⟩
  · unfold w508Capped
    rw [hprod]
    simp only [w508CappedFactorization_apply]
    rw [w12_P8_toFinset, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton,
      he3, he5, he7, he11, he13, he17, he19, he23]
    simp only [pow_one, pow_zero, mul_one, one_mul]
    ring

/-- βb `10^8`-capped pattern is a tuple in the checker ranges. -/
theorem w16_capped_tuple_betaB {M : ℕ} (hM : M ≠ 0) (hodd : Odd M)
    (hpmax : w606PmaxLE23 M) (hβ : w8BetaB M) :
    ∃ a b c d e : ℕ, a ∈ List.range' 3 14 ∧ b ∈ List.range' 1 7 ∧
      c ∈ List.range' 1 6 ∧ d ∈ List.range' 1 6 ∧ e ∈ List.range' 1 5 ∧
      w508Capped M 100000000 = 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := by
  obtain ⟨hv3, hv5, hv7, hv11, hv13, hv17, hv19, hv23⟩ := w12_betaB_exps hβ
  have hprod := Finsupp.prod_of_support_subset (w508CappedFactorization M 100000000)
    (w16_capped_support_subset hodd hpmax) (fun p e => p ^ e) (fun i _ => by simp)
  have hlog3 : w508CapExp 3 100000000 = 16 := by decide
  have hlog11 : w508CapExp 11 100000000 = 7 := by decide
  have hlog17 : w508CapExp 17 100000000 = 6 := by decide
  have hlog19 : w508CapExp 19 100000000 = 6 := by decide
  have hlog23 : w508CapExp 23 100000000 = 5 := by decide
  have he3 : min (M.factorization 3) (w508CapExp 3 100000000) =
      min (M.factorization 3) 16 := by rw [hlog3]
  have he5 : min (M.factorization 5) (w508CapExp 5 100000000) = 0 := by
    simp [hv5]
  have he7 : min (M.factorization 7) (w508CapExp 7 100000000) = 0 := by
    simp [hv7]
  have he11 : min (M.factorization 11) (w508CapExp 11 100000000) =
      min (M.factorization 11) 7 := by rw [hlog11]
  have he13 : min (M.factorization 13) (w508CapExp 13 100000000) = 0 := by
    simp [hv13]
  have he17 : min (M.factorization 17) (w508CapExp 17 100000000) =
      min (M.factorization 17) 6 := by rw [hlog17]
  have he19 : min (M.factorization 19) (w508CapExp 19 100000000) =
      min (M.factorization 19) 6 := by rw [hlog19]
  have he23 : min (M.factorization 23) (w508CapExp 23 100000000) =
      min (M.factorization 23) 5 := by rw [hlog23]
  refine ⟨min (M.factorization 3) 16, min (M.factorization 11) 7,
    min (M.factorization 17) 6, min (M.factorization 19) 6,
    min (M.factorization 23) 5, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact List.mem_range'.mpr ⟨min (M.factorization 3) 16 - 3, by omega, by omega⟩
  · exact List.mem_range'.mpr ⟨min (M.factorization 11) 7 - 1, by omega, by omega⟩
  · exact List.mem_range'.mpr ⟨min (M.factorization 17) 6 - 1, by omega, by omega⟩
  · exact List.mem_range'.mpr ⟨min (M.factorization 19) 6 - 1, by omega, by omega⟩
  · exact List.mem_range'.mpr ⟨min (M.factorization 23) 5 - 1, by omega, by omega⟩
  · unfold w508Capped
    rw [hprod]
    simp only [w508CappedFactorization_apply]
    rw [w12_P8_toFinset, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton,
      he3, he5, he7, he11, he13, he17, he19, he23]
    simp only [pow_one, pow_zero, mul_one, one_mul]
    ring

/-- **Mid checker (βa)** at cap `10^8`, thr `53`: every capped tuple, every
`q ∈ w12QsA`, every residual-case `D` with `276<D≤10^8`, `D ∣ Mc·q` satisfies
the `Ψ'` bound. This is the `w12_checkA`-form checker (cf. F1prime
`w14CheckD'` interface at thr71; here thr53 for the βa mid range).
Evaluation is **not** run (directive); soundness is `w16_mid_slack77_of_checker`. -/
def w16MidCheckerA : Prop :=
  ∀ a b c d q D : ℕ, a ∈ List.range' 1 9 → b ∈ List.range' 1 7 →
    c ∈ List.range' 1 7 → d ∈ List.range' 1 6 → q ∈ w12QsA →
    D ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) * q → 276 < D → D ≤ 100000000 →
    w8ResidualCase D →
    2 * D + 53 ≤ Psi (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (D + 1) +
      q * Psi (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (D / q + 1)

/-- **Mid checker (βb)** at cap `10^8`, thr `51`. -/
def w16MidCheckerB : Prop :=
  ∀ a b c d e q D : ℕ, a ∈ List.range' 3 14 → b ∈ List.range' 1 7 →
    c ∈ List.range' 1 6 → d ∈ List.range' 1 6 → e ∈ List.range' 1 5 →
    q ∈ w12QsB →
    D ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) * q → 276 < D → D ≤ 100000000 →
    w8ResidualCase D →
    2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (D + 1) +
      q * Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (D / q + 1)

/-- Mid soundness (βa): checker ⟹ slack `≥77` at residual `276<D≤10^8`. -/
theorem w16_mid_slack77_of_checker (hcheck : w16MidCheckerA) {M q D : ℕ}
    (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M) (hβ : w8BetaA M)
    (hDprop : D ∈ (M * q).properDivisors) (h47 : 47 < D) (h276 : 276 < D)
    (h1e8 : D ≤ 100000000) (hres : w8ResidualCase D) :
    (77 : ℤ) ≤ slack (M * q) D := by
  have hadm0 := hadm
  obtain ⟨hq, hqn, hqodd, hM0, hModd, -, hIlo, -⟩ := hadm
  have hM : M ≠ 0 := Nat.ne_of_gt hM0
  have hq64 : q ≤ 64 :=
    w807_q_le_64 (lt_of_lt_of_le hIlo (w12_I_le_betaA hM hModd hpmax hβ))
  have hqmem : q ∈ w12QsA := w12_q_mem_betaA hq hqodd hqn hβ hq64
  obtain ⟨a, b, c, d, ha, hb, hc, hd, htup⟩ :=
    w16_capped_tuple_betaA hM hModd hpmax hβ
  obtain ⟨hDdvd, -⟩ := Nat.mem_properDivisors.mp hDprop
  have hPsiq : ∀ y : ℕ, y ≤ 100000000 →
      (Psi M (y + 1) : ℤ) = (Psi (w508Capped M 100000000) (y + 1) : ℤ) := by
    intro y hy
    exact_mod_cast w16_Psi_eq_capped hM hy
  rcases dvd_mul_prime_split hq hqn hDdvd with hDM | ⟨e, heM, rfl⟩
  · have hDMc : D ∣ w508Capped M 100000000 :=
      w508_dvd_capped_of_dvd_le hM (by omega) hDM h1e8
    have hdvdMcq : D ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) * q := by
      rw [← htup]
      exact dvd_trans hDMc (dvd_mul_right _ _)
    have hcheckD := hcheck a b c d q D ha hb hc hd hqmem hdvdMcq h276 h1e8 hres
    rw [← htup] at hcheckD
    have hcheckZ : ((2 * D + 53 : ℕ) : ℤ)
        ≤ (Psi (w508Capped M 100000000) (D + 1) : ℤ) +
          (q : ℤ) * (Psi (w508Capped M 100000000) (D / q + 1) : ℤ) := by
      exact_mod_cast hcheckD
    rw [slack_mul_prime hq hqn hM D]
    unfold slack
    rw [hPsiq D h1e8, hPsiq (D / q) (le_trans (Nat.div_le_self D q) h1e8)]
    push_cast at hcheckZ
    linarith [hcheckZ]
  · have he1e8 : e ≤ 100000000 := by
      have h1 : e ≤ q * e := by
        conv_lhs => rw [← one_mul e]
        exact Nat.mul_le_mul_right e hq.pos
      omega
    have heMc : e ∣ w508Capped M 100000000 :=
      w508_dvd_capped_of_dvd_le hM (by
        rcases Nat.eq_zero_or_pos e with h0 | hpos
        · subst h0; simp at heM; omega
        · exact hpos) heM he1e8
    have hdvdMcq : q * e ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) * q := by
      rw [← htup]
      have h1 := Nat.mul_dvd_mul (dvd_refl q) heMc
      rwa [Nat.mul_comm q (w508Capped M 100000000)] at h1
    have hres' : w8ResidualCase (q * e) := hres
    have hcheckD := hcheck a b c d q (q * e) ha hb hc hd hqmem hdvdMcq h276 h1e8 hres'
    rw [← htup] at hcheckD
    have hdiv : q * e / q = e := by
      rw [Nat.mul_comm q e]; exact Nat.mul_div_cancel e hq.pos
    rw [hdiv] at hcheckD
    have hcheckZ : 2 * ((q * e : ℕ) : ℤ) + 53
        ≤ (Psi (w508Capped M 100000000) (q * e + 1) : ℤ)
          + (q : ℤ) * (Psi (w508Capped M 100000000) (e + 1) : ℤ) := by
      exact_mod_cast hcheckD
    have hgoal := slack_qe_eq (e := e) hq hqn hM e
    rw [hPsiq (q * e) h1e8, hPsiq e he1e8] at hgoal
    omega

/-- Mid soundness (βb): checker ⟹ slack `≥75` at residual `276<D≤10^8`. -/
theorem w16_mid_slack75_of_checker (hcheck : w16MidCheckerB) {M q D : ℕ}
    (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M) (hβ : w8BetaB M)
    (hDprop : D ∈ (M * q).properDivisors) (h47 : 47 < D) (h276 : 276 < D)
    (h1e8 : D ≤ 100000000) (hres : w8ResidualCase D) :
    (75 : ℤ) ≤ slack (M * q) D := by
  have hadm0 := hadm
  obtain ⟨hq, hqn, hqodd, hM0, hModd, -, hIlo, -⟩ := hadm
  have hM : M ≠ 0 := Nat.ne_of_gt hM0
  have hq29 : q ≤ 29 :=
    w807_q_le_29 (lt_of_lt_of_le hIlo (w12_I_le_betaB hM hModd hpmax hβ))
  have hqmem : q ∈ w12QsB := w12_q_mem_betaB hq hqodd hqn hβ hq29
  obtain ⟨a, b, c, d, e, ha, hb, hc, hd, he, htup⟩ :=
    w16_capped_tuple_betaB hM hModd hpmax hβ
  obtain ⟨hDdvd, -⟩ := Nat.mem_properDivisors.mp hDprop
  have hPsiq : ∀ y : ℕ, y ≤ 100000000 →
      (Psi M (y + 1) : ℤ) = (Psi (w508Capped M 100000000) (y + 1) : ℤ) := by
    intro y hy
    exact_mod_cast w16_Psi_eq_capped hM hy
  rcases dvd_mul_prime_split hq hqn hDdvd with hDM | ⟨e', heM, rfl⟩
  · have hDMc : D ∣ w508Capped M 100000000 :=
      w508_dvd_capped_of_dvd_le hM (by omega) hDM h1e8
    have hdvdMcq : D ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) * q := by
      rw [← htup]
      exact dvd_trans hDMc (dvd_mul_right _ _)
    have hcheckD := hcheck a b c d e q D ha hb hc hd he hqmem hdvdMcq h276 h1e8 hres
    rw [← htup] at hcheckD
    have hcheckZ : ((2 * D + 51 : ℕ) : ℤ)
        ≤ (Psi (w508Capped M 100000000) (D + 1) : ℤ) +
          (q : ℤ) * (Psi (w508Capped M 100000000) (D / q + 1) : ℤ) := by
      exact_mod_cast hcheckD
    rw [slack_mul_prime hq hqn hM D]
    unfold slack
    rw [hPsiq D h1e8, hPsiq (D / q) (le_trans (Nat.div_le_self D q) h1e8)]
    push_cast at hcheckZ
    linarith [hcheckZ]
  · have he1e8 : e' ≤ 100000000 := by
      have h1 : e' ≤ q * e' := by
        conv_lhs => rw [← one_mul e']
        exact Nat.mul_le_mul_right e' hq.pos
      omega
    have heMc : e' ∣ w508Capped M 100000000 :=
      w508_dvd_capped_of_dvd_le hM (by
        rcases Nat.eq_zero_or_pos e' with h0 | hpos
        · subst h0; simp at heM; omega
        · exact hpos) heM he1e8
    have hdvdMcq : q * e' ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) * q := by
      rw [← htup]
      have h1 := Nat.mul_dvd_mul (dvd_refl q) heMc
      rwa [Nat.mul_comm q (w508Capped M 100000000)] at h1
    have hres' : w8ResidualCase (q * e') := hres
    have hcheckD := hcheck a b c d e q (q * e') ha hb hc hd he hqmem hdvdMcq h276 h1e8 hres'
    rw [← htup] at hcheckD
    have hdiv : q * e' / q = e' := by
      rw [Nat.mul_comm q e']; exact Nat.mul_div_cancel e' hq.pos
    rw [hdiv] at hcheckD
    have hcheckZ : 2 * ((q * e' : ℕ) : ℤ) + 51
        ≤ (Psi (w508Capped M 100000000) (q * e' + 1) : ℤ)
          + (q : ℤ) * (Psi (w508Capped M 100000000) (e' + 1) : ℤ) := by
      exact_mod_cast hcheckD
    have hgoal := slack_qe_eq (e := e') hq hqn hM e'
    rw [hPsiq (q * e') h1e8, hPsiq e' he1e8] at hgoal
    omega

/-! ## 5. Remaining named sub-Props + assembly -/

/-- Exact-sum lift clause (mirror of the lift components of `w15ResidualDecomp`). -/
def w16ExactSumLift : Prop :=
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaA M →
    ∀ D ∈ (M * q).properDivisors, 47 < D → 276 < D → w8LiftCase D →
      ∃ p, p.Prime ∧ p ∣ D ∧ w8Cofactor D p < 12 * p ∧
        2 * D + 53 ≤ ∑ t ∈ Finset.range (D.factorization p + 1),
          p ^ (D.factorization p - t)
            * Psi (w8Cofactor (M * q) p) (w8Cofactor D p * p ^ t + 1)) ∧
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaB M →
    ∀ D ∈ (M * q).properDivisors, 47 < D → 276 < D → w8LiftCase D →
      ∃ p, p.Prime ∧ p ∣ D ∧ w8Cofactor D p < 12 * p ∧
        2 * D + 51 ≤ ∑ t ∈ Finset.range (D.factorization p + 1),
          p ^ (D.factorization p - t)
            * Psi (w8Cofactor (M * q) p) (w8Cofactor D p * p ^ t + 1))

/-- StepData existence core (wave4 Lemma-4): the remaining hard input. -/
def w16StepDataExistence : Prop :=
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaA M →
    ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D →
      sigma D + 2 ≤ 2 * D → w16StepData (M * q) D) ∧
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaB M →
    ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D →
      sigma D + 2 ≤ 2 * D → w16StepData (M * q) D)

/-- `D ∣ Mq` with `Mq` odd gives `D` odd. -/
theorem w16_odd_of_dvd_mul {M q D : ℕ} (hM : Odd M) (hq : Odd q) (hD : D ∣ M * q) :
    Odd D := by
  by_contra hnot
  have heven : Even D := Nat.not_odd_iff_even.mp hnot
  have h2dvd : 2 ∣ M * q := dvd_trans (even_iff_two_dvd.mp heven) hD
  exact (Nat.not_even_iff_odd.mpr (hM.mul hq)) (even_iff_two_dvd.mpr h2dvd)

/-- Components ⟹ `w15ResidualDecomp`: lift from `w16ExactSumLift`, mid from
checker soundness, large from StepData assembly (numeric certificates),
`Δ=1` from parity + square exclusion, `Δ≤0` from window + `σ`-bound,
excess from integrated `w15_excess_*`. -/
theorem w16ResidualDecomp_of_components (hlift : w16ExactSumLift)
    (hmidA : w16MidCheckerA) (hmidB : w16MidCheckerB)
    (hdata : w16StepDataExistence) (hdelta1 : w16Delta1SquareExclusion)
    (hwindow : w16DeltaWindow) : w15ResidualDecomp := by
  constructor
  · intro M q hadm hpmax hβ
    refine ⟨hlift.1 M q hadm hpmax hβ, ?_, ?_, ?_, ?_, w15_excess_betaA hadm hpmax hβ⟩
    · intro D hD h47 h276 hle hres
      exact w16_mid_slack77_of_checker hmidA hadm hpmax hβ hD h47 h276 hle hres
    · intro D hD hgt hres hσ2
      have hMq0 : M * q ≠ 0 := by
        obtain ⟨hq, -, -, hM0, -, -, -, -⟩ := hadm
        exact mul_ne_zero (Nat.ne_of_gt hM0) hq.ne_zero
      obtain ⟨hDdvd, -⟩ := Nat.mem_properDivisors.mp hD
      exact w16_slack77_of_stepdata hMq0 hDdvd (by omega) hgt hσ2
        (hdata.1 M q hadm hpmax hβ D hD hgt hres hσ2)
    · intro D hD hgt hres hσ1
      have hDodd : Odd D := w16_odd_of_dvd_mul hadm.2.2.2.2.1 hadm.2.2.1
        (Nat.mem_properDivisors.mp hD).1
      exact hdelta1.1 M q hadm hpmax hβ D hD hgt hres hσ1
        (w15_delta1_even_factorization hDodd hσ1)
    · intro D hD hgt hres hΔle
      by_cases h53 : 2 * D + 53 ≤ sigma D
      · have hMq0 : M * q ≠ 0 := by
          obtain ⟨hq, -, -, hM0, -, -, -, -⟩ := hadm
          exact mul_ne_zero (Nat.ne_of_gt hM0) hq.ne_zero
        have h := w16_slack_ge_of_sigma_ge hMq0 (by omega : 0 < D)
          (Nat.mem_properDivisors.mp hD).1 h53 (K := 53)
        norm_num at h
        exact h
      · have hle52 : sigma D ≤ 2 * D + 52 := by omega
        exact hwindow.1 M q hadm hpmax hβ D hD hgt hres hΔle hle52
  · intro M q hadm hpmax hβ
    refine ⟨hlift.2 M q hadm hpmax hβ, ?_, ?_, ?_, ?_, w15_excess_betaB hadm hpmax hβ⟩
    · intro D hD h47 h276 hle hres
      exact w16_mid_slack75_of_checker hmidB hadm hpmax hβ hD h47 h276 hle hres
    · intro D hD hgt hres hσ2
      have hMq0 : M * q ≠ 0 := by
        obtain ⟨hq, -, -, hM0, -, -, -, -⟩ := hadm
        exact mul_ne_zero (Nat.ne_of_gt hM0) hq.ne_zero
      obtain ⟨hDdvd, -⟩ := Nat.mem_properDivisors.mp hD
      exact w16_slack75_of_stepdata hMq0 hDdvd (by omega) hgt hσ2
        (hdata.2 M q hadm hpmax hβ D hD hgt hres hσ2)
    · intro D hD hgt hres hσ1
      have hDodd : Odd D := w16_odd_of_dvd_mul hadm.2.2.2.2.1 hadm.2.2.1
        (Nat.mem_properDivisors.mp hD).1
      exact hdelta1.2 M q hadm hpmax hβ D hD hgt hres hσ1
        (w15_delta1_even_factorization hDodd hσ1)
    · intro D hD hgt hres hΔle
      by_cases h51 : 2 * D + 51 ≤ sigma D
      · have hMq0 : M * q ≠ 0 := by
          obtain ⟨hq, -, -, hM0, -, -, -, -⟩ := hadm
          exact mul_ne_zero (Nat.ne_of_gt hM0) hq.ne_zero
        have h := w16_slack_ge_of_sigma_ge hMq0 (by omega : 0 < D)
          (Nat.mem_properDivisors.mp hD).1 h51 (K := 51)
        norm_num at h
        exact h
      · have hle50 : sigma D ≤ 2 * D + 50 := by omega
        exact hwindow.2 M q hadm hpmax hβ D hD hgt hres hΔle hle50

/-- `w12StepCost53` modulo exactly the five remaining named sub-Props. -/
theorem w16_w12StepCost53_of_components (hlift : w16ExactSumLift)
    (hmidA : w16MidCheckerA) (hmidB : w16MidCheckerB)
    (hdata : w16StepDataExistence) (hdelta1 : w16Delta1SquareExclusion)
    (hwindow : w16DeltaWindow) : w12StepCost53 :=
  w15_w12StepCost53_of_decomp
    (w16ResidualDecomp_of_components hlift hmidA hmidB hdata hdelta1 hwindow)

/-- **Headline**: `w8FitExc` modulo exactly the five remaining named sub-Props
`w16ExactSumLift`, `w16MidCheckerA`, `w16MidCheckerB`, `w16StepDataExistence`,
`w16Delta1SquareExclusion`, `w16DeltaWindow`. -/
theorem w16_w8FitExc (hlift : w16ExactSumLift)
    (hmidA : w16MidCheckerA) (hmidB : w16MidCheckerB)
    (hdata : w16StepDataExistence) (hdelta1 : w16Delta1SquareExclusion)
    (hwindow : w16DeltaWindow) : w8FitExc :=
  w12_w8FitExc (w16_w12StepCost53_of_components hlift hmidA hmidB hdata hdelta1 hwindow)

end Erdos470
/- Axiom audit (agent wave16_06_axioms_out): all headlines standard-3 only. -/
