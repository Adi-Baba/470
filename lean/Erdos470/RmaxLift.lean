import Erdos470.Rmax
import Erdos470.Sigma
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# Wave-5 item 5a: (R_max) relaxation truncation + (L') lift consequence + step-cost algebra

Scratch, transplantable, ZERO sorry. Namespace `Erdos470`, all new names `w508*`.

Components:
1. **Relaxation truncation** (wave2_03 §2.1): cap exponents at
   `K_p(D) = Nat.log p D = max{k : p^k ≤ D}`; the capped modulus `w508Capped M D`
   has *identical* `Ψ'_M(D) = Psi M (D+1)` (divisor finsets agree);
   `slack` is unchanged.  Factor bound `σ(p^a)/p^a < p/(p-1)` and the product
   transfer `∏ f*_p ≥ I(M) > 2D/(D+1)` (refined `f*`: actual factor below the
   cap, sentinel `p/(p-1)` at/above it).
2. **Lift consequence** (exact (L′⁺) from `psi_lift`): for `i ≤ a`, `p ∤ A` prime,
   `slack (A·p^a) (d·p^i) ≥ G_i·slack A d + H_i·(2d − 24p)` with
   `G_i = Σ_{j≤i} p^j`, `H_i = Σ_{j<i} p^j`; hence `d ≥ 12p ∧ slack A d ≥ 0 ⇒
   slack (A·p^a) (d·p^i) ≥ 0`, and the `i = 1` τ-form.  NOTE: this is the
   `(L′⁺)` direction (`d ≥ 12p`); the wave-3 `d_p < 12p ⇒ slack ≥ 0` theorem is
   a pattern-enumeration result, *not* an (L′) consequence — see the .md.
   Also the **general-constant** form `w508SlackC C` (§2b): both the
   24-grace (`C = 24`, condition `d ≥ 12p`) and the T2a 71-threshold forms
   (`Ψ' ≥ 2D + 47` lifts with no cofactor condition, `C = −47`) instantiate.
3. **Step-cost algebra** (wave4_03 §3–§6): the `Σ log(1+x) ≤ Σ x` step-cost
   aggregation, the `log ρ ≥ 1 − I/2 − 1/D` estimate (from
   `Real.log_le_sub_one_of_pos`), the exceptional new-3 μ threshold
   `9(I−1) < 2 ↔ I < 11/9`, all universal rational comparisons of §5–§6, the
   Padé values at `100/57` and `2/Imin`, the **unconditional** Padé inequality
   `log t > 2(u+u³/3)` (`t > 1`, derivative argument), and monotonicity of
   the §6 endpoint functions `φ, g, h` reducing them to those endpoint values.
-/

namespace Erdos470

/-! ## 1. Relaxation truncation: capped exponents -/

/-- Cap exponent `K_p(D) = max{k : p^k ≤ D}`, i.e. `Nat.log p D`. -/
def w508CapExp (p D : ℕ) : ℕ := Nat.log p D

/-- Capped factorization: `p ↦ min (v_p(M), K_p(D))`, as a `Finsupp`
(support contained in the support of `M.factorization`, hence finite). -/
noncomputable def w508CappedFactorization (M D : ℕ) : ℕ →₀ ℕ :=
  Finsupp.ofSupportFinite (fun p => min (M.factorization p) (w508CapExp p D)) (by
    apply Set.Finite.subset (Finset.finite_toSet M.factorization.support)
    intro p hp
    simp only [Function.support, ne_eq, Set.mem_setOf_eq] at hp
    simp only [Finset.mem_coe, Finsupp.mem_support_iff]
    exact fun h0 => hp (by rw [h0]; exact min_eq_left (Nat.zero_le _)))

/-- The capped modulus `∏ p^{min(v_p(M), K_p(D))}`. -/
noncomputable def w508Capped (M D : ℕ) : ℕ := (w508CappedFactorization M D).prod (· ^ ·)

theorem w508CappedFactorization_apply (M D p : ℕ) :
    w508CappedFactorization M D p = min (M.factorization p) (w508CapExp p D) := by
  simp only [w508CappedFactorization, Finsupp.ofSupportFinite_coe]

theorem w508CappedFactorization_le (M D : ℕ) :
    w508CappedFactorization M D ≤ M.factorization := by
  intro p
  rw [w508CappedFactorization_apply]
  exact min_le_left _ _

theorem w508Capped_dvd (M D : ℕ) : w508Capped M D ∣ M :=
  Nat.prod_pow_dvd_of_le_factorization (w508CappedFactorization_le M D)

theorem w508_factorization_capped (M D : ℕ) :
    (w508Capped M D).factorization = w508CappedFactorization M D :=
  Nat.factorization_prod_pow_eq_self_of_le_factorization (w508CappedFactorization_le M D)

theorem w508Capped_ne_zero {M D : ℕ} (hM : M ≠ 0) : w508Capped M D ≠ 0 := by
  intro h0
  exact hM (Nat.eq_zero_of_zero_dvd (h0 ▸ w508Capped_dvd M D))

theorem w508CappedFactorization_apply_le_capExp (M D p : ℕ) :
    w508CappedFactorization M D p ≤ w508CapExp p D := by
  rw [w508CappedFactorization_apply]; exact min_le_right _ _

/-- Key bound: if `e ≤ D` (and `0 < e`) then every exponent of `e` is at most
the cap: `v_p(e) ≤ K_p(D)`, since `p^{v_p(e)} ∣ e ≤ D`. -/
theorem w508_factorization_le_capExp {e D p : ℕ} (he0 : 0 < e) (heD : e ≤ D) :
    e.factorization p ≤ w508CapExp p D := by
  by_cases hγ : e.factorization p = 0
  · rw [hγ]; exact Nat.zero_le _
  · have hp : p.Prime := by
      by_contra hnp
      exact hγ (Nat.factorization_eq_zero_of_not_prime e hnp)
    have hpow : p ^ e.factorization p ≤ D :=
      le_trans (Nat.le_of_dvd he0 (Nat.ordProj_dvd e p)) heD
    exact Nat.le_log_of_pow_le hp.one_lt hpow

/-- If `e ∣ M` and `e ≤ D` then `e ∣ w508Capped M D`: its exponents are
`≤ min(v_p(M), K_p(D))` componentwise. -/
theorem w508_dvd_capped_of_dvd_le {M D e : ℕ} (hM : M ≠ 0) (he0 : 0 < e)
    (heM : e ∣ M) (heD : e ≤ D) : e ∣ w508Capped M D := by
  have hcap0 : w508Capped M D ≠ 0 := w508Capped_ne_zero hM
  rw [← Nat.factorization_le_iff_dvd (Nat.ne_of_gt he0) hcap0, w508_factorization_capped]
  intro p
  rw [w508CappedFactorization_apply]
  have h1 : e.factorization p ≤ M.factorization p :=
    (Nat.factorization_le_iff_dvd (Nat.ne_of_gt he0) hM).mpr heM p
  exact le_min h1 (w508_factorization_le_capExp he0 heD)

/-- **Truncation lemma**: `Ψ'_M(D)` is unchanged by capping the exponents of
`M` at `K_p(D)`. -/
theorem w508_Psi_eq_capped {M D : ℕ} (hM : M ≠ 0) :
    Psi M (D + 1) = Psi (w508Capped M D) (D + 1) := by
  rw [Psi_eq_sum_filter M D, Psi_eq_sum_filter (w508Capped M D) D]
  have hcap0 : w508Capped M D ≠ 0 := w508Capped_ne_zero hM
  have hset : M.divisors.filter (fun e => e ≤ D)
      = (w508Capped M D).divisors.filter (fun e => e ≤ D) := by
    ext e
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨heM, -⟩, heD⟩
      have he0 : 0 < e := Nat.pos_of_dvd_of_pos heM (Nat.pos_of_ne_zero hM)
      exact ⟨⟨w508_dvd_capped_of_dvd_le hM he0 heM heD, hcap0⟩, heD⟩
    · rintro ⟨⟨heCap, -⟩, heD⟩
      exact ⟨⟨dvd_trans heCap (w508Capped_dvd M D), hM⟩, heD⟩
  rw [hset]

/-- Slack is unchanged by capping. -/
theorem w508_slack_eq_capped {M D : ℕ} (hM : M ≠ 0) :
    slack M D = slack (w508Capped M D) D := by
  unfold slack
  rw [w508_Psi_eq_capped hM]

/-- `v_p(D) ≤ β_p` for the capped vector whenever `D ∣ M`: `β_p` stays above
the `D`-exponents. -/
theorem w508_dvd_factorization_le_capped {M D : ℕ} (hM : M ≠ 0) (hD : D ∣ M)
    (hD0 : 0 < D) (p : ℕ) :
    D.factorization p ≤ w508CappedFactorization M D p := by
  rw [w508CappedFactorization_apply]
  have h1 : D.factorization p ≤ M.factorization p :=
    (Nat.factorization_le_iff_dvd (Nat.ne_of_gt hD0) hM).mpr hD p
  exact le_min h1 (w508_factorization_le_capExp hD0 (le_refl D))

/-- Cap characterization: `p^{K_p(D)} ≤ D` for `D ≠ 0`. -/
theorem w508_pow_capExp_le {p D : ℕ} (hD : D ≠ 0) : p ^ w508CapExp p D ≤ D :=
  Nat.pow_log_le_self p hD

/-! ## 1b. Factor bound and admissibility transfer -/

/-- Finite factor bound: `σ(p^a)/p^a < p/(p−1)` in ℚ (supremum at the cap). -/
theorem w508_sigma_prime_pow_div_lt {p a : ℕ} (hp : p.Prime) :
    (sigma (p ^ a) : ℚ) / (p ^ a : ℚ) < (p : ℚ) / ((p : ℚ) - 1) := by
  have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hppos : (0 : ℚ) < p := by linarith
  have hpa : (0 : ℚ) < (p ^ a : ℚ) := by positivity
  have hpm1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  rw [sigma_prime_pow_sum hp]
  rw [div_lt_div_iff₀ hpa hpm1]
  have hgeom : ((∑ i ∈ Finset.range (a + 1), (p : ℚ) ^ i)) * ((p : ℚ) - 1)
      = (p : ℚ) ^ (a + 1) - 1 := geom_sum_mul (p : ℚ) (a + 1)
  have hcast : ((∑ i ∈ Finset.range (a + 1), p ^ i : ℕ) : ℚ)
      = ∑ i ∈ Finset.range (a + 1), (p : ℚ) ^ i := by push_cast; rfl
  rw [hcast]
  have hsucc : (p : ℚ) * (p : ℚ) ^ a = (p : ℚ) ^ (a + 1) := (pow_succ' (p : ℚ) a).symm
  rw [hsucc]
  linarith [hgeom]

theorem w508_sigma_prime_pow_div_le {p a : ℕ} (hp : p.Prime) :
    (sigma (p ^ a) : ℚ) / (p ^ a : ℚ) ≤ (p : ℚ) / ((p : ℚ) - 1) :=
  le_of_lt (w508_sigma_prime_pow_div_lt hp)

/-- `I(M)` as the product of the actual prime-power factors. -/
theorem w508_I_eq_prod {M : ℕ} (hM : M ≠ 0) :
    I M = ∏ p ∈ M.primeFactors,
      (sigma (p ^ M.factorization p) : ℚ) / (p ^ M.factorization p : ℚ) := by
  unfold I
  have hsig : (sigma M : ℚ)
      = ∏ p ∈ M.primeFactors, (sigma (p ^ M.factorization p) : ℚ) := by
    rw [sigma_eq_arith,
      ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hM]
    push_cast
    apply Finset.prod_congr rfl
    intro p hp
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    simp only [mul_one]
    rw [sigma_prime_pow_sum hpprime]
    push_cast
    rfl
  have hMprod : (M : ℚ) = ∏ p ∈ M.primeFactors, (p ^ M.factorization p : ℚ) := by
    have h := Nat.prod_primeFactors_pow_factorization hM
    have h2 : (M : ℚ) = ((∏ p ∈ M.primeFactors, p ^ M.factorization p : ℕ) : ℚ) := by
      exact_mod_cast h
    rw [h2]; simp
  rw [hsig, hMprod, ← Finset.prod_div_distrib]

/-- The refined relaxed factor `f*_p`: actual factor below the cap,
sentinel `p/(p−1)` at/above the cap. -/
def w508RelFactor (M D p : ℕ) : ℚ :=
  if M.factorization p < w508CapExp p D
  then (sigma (p ^ M.factorization p) : ℚ) / (p ^ M.factorization p : ℚ)
  else (p : ℚ) / ((p : ℚ) - 1)

theorem w508_factor_le_relFactor {M D p : ℕ} (hp : p.Prime) :
    (sigma (p ^ M.factorization p) : ℚ) / (p ^ M.factorization p : ℚ)
      ≤ w508RelFactor M D p := by
  unfold w508RelFactor
  split_ifs with h
  · exact le_refl _
  · exact w508_sigma_prime_pow_div_le hp

/-- Product transfer: `I(M) ≤ ∏ f*_p` over the prime factors of `M`. -/
theorem w508_I_le_prod_relFactor {M D : ℕ} (hM : M ≠ 0) :
    I M ≤ ∏ p ∈ M.primeFactors, w508RelFactor M D p := by
  rw [w508_I_eq_prod hM]
  apply Finset.prod_le_prod
  · intro p hp
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    positivity
  · intro p hp
    exact w508_factor_le_relFactor (Nat.prime_of_mem_primeFactors hp)

/-- Monotonicity of `x ↦ 2x/(x+1)` on ℚ. -/
theorem w508_two_div_mono {x y : ℚ} (hx : 0 ≤ x) (hxy : x < y) :
    2 * x / (x + 1) < 2 * y / (y + 1) := by
  have h1 : (0 : ℚ) < x + 1 := by linarith
  have h2 : (0 : ℚ) < y + 1 := by linarith
  rw [div_lt_div_iff₀ h1 h2]
  linarith

/-- **Admissibility transfer**: if `2q/(q+1) < I(M)` and `D < q`, then the
relaxed factor product exceeds `2D/(D+1)`. -/
theorem w508_twoD_div_lt_prod_relFactor {M D q : ℕ} (hM : M ≠ 0)
    (hDq : D < q) (hadm : 2 * (q : ℚ) / ((q : ℚ) + 1) < I M) :
    2 * (D : ℚ) / ((D : ℚ) + 1) < ∏ p ∈ M.primeFactors, w508RelFactor M D p := by
  have hmono : 2 * (D : ℚ) / ((D : ℚ) + 1) < 2 * (q : ℚ) / ((q : ℚ) + 1) := by
    apply w508_two_div_mono (by positivity)
    exact_mod_cast hDq
  exact lt_of_lt_of_le (lt_trans hmono hadm) (w508_I_le_prod_relFactor hM)

/-! ## 2. Lift consequence (exact (L′⁺) slack form from `psi_lift`) -/

/-- Sum identities: `G_i = p^i + H_i` and `G_i = 1 + p·H_i`, where
`G_i = Σ_{j<i+1} p^j`, `H_i = Σ_{j<i} p^j` (in ℕ). -/
theorem w508_geom_identities (p i : ℕ) :
    (∑ j ∈ Finset.range (i + 1), p ^ j) = p ^ i + ∑ j ∈ Finset.range i, p ^ j ∧
    (∑ j ∈ Finset.range (i + 1), p ^ j) = 1 + p * ∑ j ∈ Finset.range i, p ^ j := by
  constructor
  · rw [Finset.sum_range_succ]; exact Nat.add_comm _ _
  · rw [Finset.sum_range_succ']
    simp only [pow_zero]
    rw [Finset.mul_sum, Nat.add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [pow_succ']

/-- **(L′⁺) slack form, general `i`**: with `G_i = Σ_{j≤i} p^j` and
`H_i = Σ_{j<i} p^j`,
`slack (A·p^a) (d·p^i) ≥ G_i · slack A d + H_i · (2d − 24p)` (in ℤ).
No hypothesis on `d` or on `slack A d` is needed for this inequality. -/
theorem w508_slack_lift_general {A p a d i : ℕ} (hA : A ≠ 0) (hp : p.Prime)
    (hpA : ¬ p ∣ A) (hi : i ≤ a) :
    ((∑ j ∈ Finset.range (i + 1), p ^ j : ℕ) : ℤ) * slack A d
      + ((∑ j ∈ Finset.range i, p ^ j : ℕ) : ℤ) * (2 * (d : ℤ) - 24 * (p : ℤ))
      ≤ slack (A * p ^ a) (d * p ^ i) := by
  have hlift := psi_lift A p a d i hA hp hpA hi
  have hliftZ : ((Psi A (d + 1) : ℤ)) * ((∑ j ∈ Finset.range (i + 1), p ^ j : ℕ) : ℤ)
      ≤ (Psi (A * p ^ a) (d * p ^ i + 1) : ℤ) := by
    exact_mod_cast hlift
  obtain ⟨hG1, hG2⟩ := w508_geom_identities p i
  have hG1Z : ((∑ j ∈ Finset.range (i + 1), p ^ j : ℕ) : ℤ)
      = (p : ℤ) ^ i + ((∑ j ∈ Finset.range i, p ^ j : ℕ) : ℤ) := by exact_mod_cast hG1
  have hG2Z : ((∑ j ∈ Finset.range (i + 1), p ^ j : ℕ) : ℤ)
      = 1 + (p : ℤ) * ((∑ j ∈ Finset.range i, p ^ j : ℕ) : ℤ) := by exact_mod_cast hG2
  have hcastpow : (((d * p ^ i : ℕ)) : ℤ) = (d : ℤ) * (p : ℤ) ^ i := by push_cast; ring
  unfold slack
  rw [hcastpow]
  nlinarith [hliftZ, hG1Z, hG2Z]

/-- **(L′⁺) reach**: if `slack A d ≥ 0` and `d ≥ 12p`, then
`slack (A·p^a) (d·p^i) ≥ 0` for every `i ≤ a`. -/
theorem w508_slack_lift_of_ge {A p a d i : ℕ} (hA : A ≠ 0) (hp : p.Prime)
    (hpA : ¬ p ∣ A) (hi : i ≤ a) (hslack : 0 ≤ slack A d) (hd : 12 * p ≤ d) :
    0 ≤ slack (A * p ^ a) (d * p ^ i) := by
  have hgen := w508_slack_lift_general hA hp hpA hi (A := A) (p := p) (a := a) (d := d) (i := i)
  have hG : (0 : ℤ) ≤ ((∑ j ∈ Finset.range (i + 1), p ^ j : ℕ) : ℤ) := by positivity
  have hH : (0 : ℤ) ≤ ((∑ j ∈ Finset.range i, p ^ j : ℕ) : ℤ) := by positivity
  have hterm : (0 : ℤ) ≤ 2 * (d : ℤ) - 24 * (p : ℤ) := by
    have : ((12 * p : ℕ) : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
    push_cast at this; linarith
  have h1 : (0 : ℤ) ≤ ((∑ j ∈ Finset.range (i + 1), p ^ j : ℕ) : ℤ) * slack A d :=
    mul_nonneg hG hslack
  have h2 : (0 : ℤ) ≤ ((∑ j ∈ Finset.range i, p ^ j : ℕ) : ℤ)
      * (2 * (d : ℤ) - 24 * (p : ℤ)) := mul_nonneg hH hterm
  linarith

/-- **(L′⁺) at `i = 1`, explicit**: `slack (A·p^a) (d·p) ≥ (1+p)·slack A d + (2d − 24p)`. -/
theorem w508_slack_lift_one {A p a d : ℕ} (hA : A ≠ 0) (hp : p.Prime)
    (hpA : ¬ p ∣ A) (ha : 1 ≤ a) :
    (1 + (p : ℤ)) * slack A d + (2 * (d : ℤ) - 24 * (p : ℤ))
      ≤ slack (A * p ^ a) (d * p) := by
  have hgen := w508_slack_lift_general hA hp hpA (i := 1) ha (A := A) (p := p) (a := a) (d := d)
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero] at hgen
  have hG : ((∑ j ∈ Finset.range (1 + 1), p ^ j : ℕ) : ℤ) = 1 + (p : ℤ) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; push_cast; ring
  rw [hG] at hgen
  have hpow : d * p ^ (1 : ℕ) = d * p := by rw [pow_one]
  rw [hpow] at hgen
  simpa using hgen

/-- **τ-form at `i = 1`** (with `τ = slack` in project notation):
if `slack A d ≥ 0` then `2d − 24p ≤ slack (A·p^a) (d·p)`. -/
theorem w508_tau_lift_one {A p a d : ℕ} (hA : A ≠ 0) (hp : p.Prime)
    (hpA : ¬ p ∣ A) (ha : 1 ≤ a) (hslack : 0 ≤ slack A d) :
    2 * (d : ℤ) - 24 * (p : ℤ) ≤ slack (A * p ^ a) (d * p) := by
  have h := w508_slack_lift_one hA hp hpA ha (A := A) (p := p) (a := a) (d := d)
  have hp0 : (0 : ℤ) ≤ 1 + (p : ℤ) := by positivity
  have h1 : (0 : ℤ) ≤ (1 + (p : ℤ)) * slack A d := mul_nonneg hp0 hslack
  linarith

/-- Corollary form matching the wave-3 setup notation: write the modulus as
`M = C · p^a` (`p ∤ C`) and the target divisor as `D = d · p^i` (`i ≤ a`);
if `d ≥ 12p` and `slack C d ≥ 0` then `slack M D ≥ 0`. -/
theorem w508_slack_lift_cofactor {C M p a d i : ℕ} (hM : M = C * p ^ a)
    (hC : C ≠ 0) (hp : p.Prime) (hpC : ¬ p ∣ C) (hi : i ≤ a)
    (hslack : 0 ≤ slack C d) (hd : 12 * p ≤ d) :
    0 ≤ slack M (d * p ^ i) := by
  rw [hM]
  exact w508_slack_lift_of_ge hC hp hpC hi hslack hd

/-! ## 3. Step-cost algebra core (wave4_03 §3, §5, §6) -/

/-- `log (1+x) ≤ x` for `x > -1` (from `Real.log_le_sub_one_of_pos`). -/
theorem w508_log_one_add_le {x : ℝ} (hx : -1 < x) : Real.log (1 + x) ≤ x := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + x by linarith)
  linarith

/-- Step-cost aggregation: if every step has cost `c i ≥ m·D·x i` (i.e. step
cost `μ i = c i/(D·x i) ≥ m`), then `∑ c ≥ m·D·∑ log(1+x i)`. -/
theorem w508_stepcost_sum_le {ι : Type*} (T : Finset ι) (x c : ι → ℝ) {D m : ℝ}
    (hD : 0 ≤ D) (hm : 0 ≤ m) (hx : ∀ i ∈ T, -1 < x i)
    (hmu : ∀ i ∈ T, m * D * x i ≤ c i) :
    m * D * (∑ i ∈ T, Real.log (1 + x i)) ≤ ∑ i ∈ T, c i := by
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun i hi => ?_) (Finset.sum_le_sum hmu)
  exact mul_le_mul_of_nonneg_left (w508_log_one_add_le (hx i hi)) (mul_nonneg hm hD)

/-- The `log ρ` lower estimate (wave4 §3): `log(2/I) − log(1+1/D) ≥ 1 − I/2 − 1/D`,
from `log(1+1/D) ≤ 1/D` and `1 − I/2 ≤ log(2/I)` (both instances of
`Real.log_le_sub_one_of_pos` / `Real.one_sub_inv_le_log_of_pos`). -/
theorem w508_log_rho_ge {I D : ℝ} (hI : 0 < I) (hD : 0 < D) :
    (1 - I / 2) - 1 / D ≤ Real.log (2 / I) - Real.log (1 + 1 / D) := by
  have h1 : Real.log (1 + 1 / D) ≤ 1 / D := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / D by positivity)
    linarith
  have h2 : (1 : ℝ) - I / 2 ≤ Real.log (2 / I) := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 / I by positivity)
    have hinv : (2 / I)⁻¹ = I / 2 := by rw [inv_div]
    rw [hinv] at h
    exact h
  linarith

/-- `ρ = (2/I)/(1+1/D)` with `I = σ/D`: `log ρ = log(2/I) − log(1+1/D)`. -/
theorem w508_log_rho_eq {σ D : ℝ} (hσ : σ ≠ 0) (hD : D ≠ 0) (hD1 : D + 1 ≠ 0) :
    Real.log (2 * D ^ 2 / ((D + 1) * σ))
      = Real.log (2 / (σ / D)) - Real.log (1 + 1 / D) := by
  have harg : 2 * D ^ 2 / ((D + 1) * σ) = (2 / (σ / D)) / (1 + 1 / D) := by
    field_simp
  have hne1 : (2 : ℝ) / (σ / D) ≠ 0 := by
    apply div_ne_zero (by norm_num)
    exact div_ne_zero hσ hD
  have hne2 : (1 : ℝ) + 1 / D ≠ 0 := by
    rw [show (1 : ℝ) + 1 / D = (D + 1) / D by field_simp]
    exact div_ne_zero hD1 hD
  rw [harg, Real.log_div hne1 hne2]

/-- Multiplied form: `2D·log ρ ≥ Δ − 2` where `Δ = D(2−I)`. -/
theorem w508_twoD_log_rho_ge {I D : ℝ} (hI : 0 < I) (hD : 0 < D) :
    D * (2 - I) - 2 ≤ 2 * D * (Real.log (2 / I) - Real.log (1 + 1 / D)) := by
  have hge := w508_log_rho_ge hI hD
  have hmul := mul_le_mul_of_nonneg_left hge (show (0 : ℝ) ≤ 2 * D by positivity)
  have heq : 2 * D * ((1 - I / 2) - 1 / D) = D * (2 - I) - 2 := by
    field_simp
  rw [heq] at hmul
  exact hmul

/-- Exceptional new-prime-3 step 0 (wave4 §5): `μ = 9(I−1)`, and
`μ < 2 ↔ I < 11/9`. -/
theorem w508_mu_new3_lt_two_iff {I : ℚ} : 9 * (I - 1) < 2 ↔ I < 11 / 9 := by
  constructor <;> intro h <;> linarith

theorem w508_mu_new3_ge_two_iff {I : ℚ} : 2 ≤ 9 * (I - 1) ↔ 11 / 9 ≤ I := by
  constructor <;> intro h <;> linarith

/-- Crude step bound wrapper: `A·U ≤ c` and `1/B < U` give `A/B < c`
(the form `μ ≥ q^{t+1}S_k·U > qS_k/23` of wave4 §4). -/
theorem w508_mu_crude {c A U B : ℚ} (hA : 0 < A) (hc : A * U ≤ c) (hU : 1 / B < U) :
    A / B < c := by
  have h : A * (1 / B) < A * U := mul_lt_mul_of_pos_left hU hA
  have he : A * (1 / B) = A / B := by ring
  linarith

/-- Crude threshold: `2 < qS/23` once `qS > 46` (wave4 §5 crude cases). -/
theorem w508_mu_gt_two_of {q S : ℚ} (h : 46 < q * S) : 2 < q * S / 23 := by linarith

/-- Sentinel step bound (wave4 §4): `μ > (q^{K_q} − 1)/23`, and
`q^{K_q} > D/23` with `D > 10^8` gives `μ > 2`. -/
theorem w508_mu_sentinel_gt_two {K D : ℚ} (hD : 100000000 < D) (hK : D / 23 < K) :
    2 < (K - 1) / 23 := by linarith

/-! ### Universal rational comparisons of wave4 §5–§6 (exact `norm_num`) -/

theorem w508_num_49_23 : (2 : ℚ) < 49 / 23 := by norm_num
theorem w508_num_56_23 : (2 : ℚ) < 56 / 23 := by norm_num
theorem w508_num_155_23 : (2 : ℚ) < 155 / 23 := by norm_num
theorem w508_num_120_23 : (2 : ℚ) < 120 / 23 := by norm_num
theorem w508_num_351_35 : (2 : ℚ) < 351 / 35 := by norm_num
theorem w508_num_36_43_437 : (2 : ℚ) < 36 * (480 / 437 - 1) := by norm_num
theorem w508_num_25_recip : (2 : ℚ) < 25 * (1 / 19 + 1 / 23) := by norm_num
theorem w508_num_1053_437 : (12 / 5 : ℚ) < 1053 / 437 := by norm_num
theorem w508_num_750_312 : (12 / 5 : ℚ) < 750 / 312 := by norm_num
theorem w508_num_2744_437 : (12 / 5 : ℚ) < 2744 / 437 := by norm_num
theorem w508_num_169_23 : (12 / 5 : ℚ) < 169 / 23 := by norm_num
theorem w508_num_recip_437_529 : (1 / 375 : ℚ) < 1 / 437 + 1 / 529 := by norm_num
theorem w508_num_recip_323_391_437 : (32 / 10000 : ℚ) < 1 / 323 + 1 / 391 + 1 / 437 := by norm_num
theorem w508_num_recip_323_361 : (32 / 10000 : ℚ) < 1 / 323 + 1 / 361 := by norm_num
theorem w508_num_recip_391_529 : (32 / 10000 : ℚ) < 1 / 391 + 1 / 529 := by norm_num
theorem w508_num_recip_437_529' : (32 / 10000 : ℚ) < 1 / 437 + 1 / 529 := by norm_num

/-- `Imin = f₁₉(2)·f₂₃(2) = 210693/190969` (wave4 §6 I-min lemma). -/
def w508Imin : ℚ := 210693 / 190969

theorem w508_Imin_eq : w508Imin = ((1 + 19 + 19 ^ 2 : ℚ) / 19 ^ 2) * ((1 + 23 + 23 ^ 2 : ℚ) / 23 ^ 2) := by
  norm_num [w508Imin]

theorem w508_Imin_gt : (27 / 25 : ℚ) < w508Imin := by norm_num [w508Imin]
theorem w508_Imin_lt_57_50 : w508Imin < 57 / 50 := by norm_num [w508Imin]
theorem w508_Imin_lt_11_9 : w508Imin < 11 / 9 := by norm_num [w508Imin]
theorem w508_Imin_lt_triple : w508Imin < (18 / 17 : ℚ) * (20 / 19) * (24 / 23) := by
  norm_num [w508Imin]
theorem w508_num_144_115 : (11 / 9 : ℚ) < 144 / 115 := by norm_num
theorem w508_num_192_161 : (57 / 50 : ℚ) < 192 / 161 := by norm_num
theorem w508_num_11_triple : (57 / 50 : ℚ) < (12 / 11 : ℚ) * (20 / 19) * (24 / 23) := by norm_num

/-- 11-exclusion pairs (wave4 §6): `f₁₁(3)·f_q(2) > 57/50` for `q = 13,17,19,23`,
where `f₁₁(3) = 1464/1331`. -/
theorem w508_pair_11_13 : (57 / 50 : ℚ) < (1464 / 1331) * (183 / 169) := by norm_num
theorem w508_pair_11_17 : (57 / 50 : ℚ) < (1464 / 1331) * (307 / 289) := by norm_num
theorem w508_pair_11_19 : (57 / 50 : ℚ) < (1464 / 1331) * (381 / 361) := by norm_num
theorem w508_pair_11_23 : (57 / 50 : ℚ) < (1464 / 1331) * (553 / 529) := by norm_num

/-! ### Padé log values (wave4 §6): rational values unconditional;
the log inequality itself isolated as hypothesis -/

/-- Padé lower-bound function `2(u + u³/3)`, `u = (t−1)/(t+1)`, over ℚ. -/
def w508PadeLB (t : ℚ) : ℚ := let u := (t - 1) / (t + 1); 2 * (u + u ^ 3 / 3)

theorem w508_pade_100_57 : (83 / 150 : ℚ) < w508PadeLB (100 / 57) := by
  norm_num [w508PadeLB]

theorem w508_phi57_pade_pos : (0 : ℚ) < 4 * (57 / 50) - 17 / 3 + 2 * w508PadeLB (100 / 57) := by
  norm_num [w508PadeLB]

theorem w508_g57_pade_pos : (0 : ℚ) < (57 / 50) - 2 + (12 / 5) * w508PadeLB (100 / 57) := by
  norm_num [w508PadeLB]

theorem w508_hImin_pade_pos :
    (0 : ℚ) < 4 * w508Imin - 29 / 5 + (12 / 5) * w508PadeLB (2 / w508Imin) := by
  norm_num [w508Imin, w508PadeLB]

/-- Conditional `φ(57/50) > 0`: assuming the Padé bound
`w508PadeLB(100/57) ≤ log(100/57)` (the one analytic input), the endpoint
value in wave4 §6 is positive. -/
theorem w508_phi57_pos_of_pade
    (hlog : ((w508PadeLB (100 / 57) : ℚ) : ℝ) ≤ Real.log (100 / 57 : ℝ)) :
    (0 : ℝ) < 4 * (57 / 50) - 17 / 3 + 2 * Real.log (2 / (57 / 50 : ℝ)) := by
  have h83 : ((83 / 150 : ℚ) : ℝ) < ((w508PadeLB (100 / 57) : ℚ) : ℝ) := by
    exact_mod_cast w508_pade_100_57
  have harg : (2 : ℝ) / (57 / 50) = 100 / 57 := by norm_num
  rw [harg]
  have hnum : (0 : ℝ) ≤ 4 * (57 / 50) - 17 / 3 + 2 * ((83 / 150 : ℚ) : ℝ) := by norm_num
  push_cast at h83 hnum ⊢
  linarith

/-- Conditional `g(57/50) > 0` (wave4 §6 small subcase, `y₃ = 0` endpoint). -/
theorem w508_g57_pos_of_pade
    (hlog : ((w508PadeLB (100 / 57) : ℚ) : ℝ) ≤ Real.log (100 / 57 : ℝ)) :
    (0 : ℝ) < (57 / 50) - 2 + (12 / 5) * Real.log (2 / (57 / 50 : ℝ)) := by
  have h83 : ((83 / 150 : ℚ) : ℝ) < ((w508PadeLB (100 / 57) : ℚ) : ℝ) := by
    exact_mod_cast w508_pade_100_57
  have harg : (2 : ℝ) / (57 / 50) = 100 / 57 := by norm_num
  rw [harg]
  have hnum : (0 : ℝ) < (57 / 50) - 2 + (12 / 5) * ((83 / 150 : ℚ) : ℝ) := by norm_num
  push_cast at h83 hnum ⊢
  linarith

/-- Conditional `h(Imin) > 0` (wave4 §6 small subcase, `y₃ = 1` endpoint),
assuming the Padé bound at `t = 2/Imin`. -/
theorem w508_hImin_pos_of_pade
    (hlog : ((w508PadeLB (2 / w508Imin) : ℚ) : ℝ)
      ≤ Real.log ((2 / w508Imin : ℚ) : ℝ)) :
    (0 : ℝ) < 4 * (w508Imin : ℝ) - 29 / 5 + (12 / 5) * Real.log (2 / (w508Imin : ℝ)) := by
  have harg : ((2 / w508Imin : ℚ) : ℝ) = 2 / (w508Imin : ℝ) := by push_cast; ring
  rw [harg] at hlog
  have hnumQ : (0 : ℚ) < 4 * w508Imin - 29 / 5 + (12 / 5) * w508PadeLB (2 / w508Imin) :=
    w508_hImin_pade_pos
  have hnum : (0 : ℝ) < 4 * (w508Imin : ℝ) - 29 / 5
      + (12 / 5) * ((w508PadeLB (2 / w508Imin) : ℚ) : ℝ) := by
    have hcast : ((4 * w508Imin - 29 / 5 + (12 / 5) * w508PadeLB (2 / w508Imin) : ℚ) : ℝ)
        > 0 := by exact_mod_cast hnumQ
    push_cast at hcast
    linarith [hcast]
  linarith

/-! ### Padé log inequality, unconditional (derivative argument)

For `t > 1`, `u = (t−1)/(t+1)`: `log t > 2(u + u³/3)`.  Proof: the difference
`f(t) = log t − 2(u + u³/3)` has `f(1) = 0` and
`f'(t) = 1/t − 4(1+u²)/(t+1)² = (t−1)⁴/(t(t+1)⁴) > 0` for `t > 1`. -/

/-- The Padé expression as a real function. -/
noncomputable def w508PadeFun (t : ℝ) : ℝ := let u := (t - 1) / (t + 1); 2 * (u + u ^ 3 / 3)

theorem w508_pade_hasDeriv (x : ℝ) (hx : x + 1 ≠ 0) :
    HasDerivAt w508PadeFun (2 * (1 + ((x - 1) / (x + 1)) ^ 2) * (2 / (x + 1) ^ 2)) x := by
  have hu : HasDerivAt (fun t : ℝ => (t - 1) / (t + 1)) (2 / (x + 1) ^ 2) x := by
    have h1 : HasDerivAt (fun t : ℝ => t - 1) 1 x := by
      simpa using (hasDerivAt_id x).sub_const (1 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => t + 1) 1 x := by
      simpa using (hasDerivAt_id x).add_const (1 : ℝ)
    have h := HasDerivAt.div h1 h2 hx
    have he : (1 * (x + 1) - (x - 1) * 1) / (x + 1) ^ 2 = 2 / (x + 1) ^ 2 := by
      congr 1; ring
    rw [he] at h
    exact h
  have h3 := hu.fun_pow 3
  have h3d := h3.div_const (3 : ℝ)
  have hadd := hu.fun_add h3d
  have hmul := hadd.const_mul (2 : ℝ)
  have he : (2 : ℝ) * (2 / (x + 1) ^ 2
        + (((3 : ℕ) : ℝ) * ((x - 1) / (x + 1)) ^ (3 - 1) * (2 / (x + 1) ^ 2)) / 3)
      = 2 * (1 + ((x - 1) / (x + 1)) ^ 2) * (2 / (x + 1) ^ 2) := by
    push_cast; ring
  rw [he] at hmul
  exact hmul

theorem w508_pade_deriv_pos (x : ℝ) (hx : 1 < x) :
    0 < x⁻¹ - 2 * (1 + ((x - 1) / (x + 1)) ^ 2) * (2 / (x + 1) ^ 2) := by
  have heq : x⁻¹ - 2 * (1 + ((x - 1) / (x + 1)) ^ 2) * (2 / (x + 1) ^ 2)
      = (x - 1) ^ 4 / (x * (x + 1) ^ 4) := by
    field_simp
    ring
  rw [heq]
  positivity

/-- **Padé**: for `1 < t`, `2(u + u³/3) < log t` with `u = (t−1)/(t+1)`. -/
theorem w508_pade_log_lt (t : ℝ) (ht : 1 < t) : w508PadeFun t < Real.log t := by
  set f : ℝ → ℝ := fun x => Real.log x - w508PadeFun x with hf
  set f' : ℝ → ℝ := fun x => x⁻¹ - 2 * (1 + ((x - 1) / (x + 1)) ^ 2) * (2 / (x + 1) ^ 2) with hf'
  have hderiv : ∀ x : ℝ, 0 < x → HasDerivAt f (f' x) x := by
    intro x hx
    have hlog := Real.hasDerivAt_log (show x ≠ 0 by linarith)
    have hp := w508_pade_hasDeriv x (show x + 1 ≠ 0 by linarith)
    exact HasDerivAt.sub hlog hp
  have hmono : StrictMonoOn f (Set.Ici 1) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 1)
    · intro x hx
      exact ((hderiv x (by simp only [Set.mem_Ici] at hx; linarith)).differentiableAt).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hderiv x (by have h := Set.mem_Ioi.mp hx; linarith)).hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact w508_pade_deriv_pos x (Set.mem_Ioi.mp hx)
  have hlt := hmono (show (1 : ℝ) ∈ Set.Ici 1 by simp) (show t ∈ Set.Ici 1 by simp; linarith) ht
  have hf1 : f 1 = 0 := by simp [hf, w508PadeFun]
  rw [hf1] at hlt
  simp only [hf] at hlt
  linarith

/-- Padé at rational points, in the `w508PadeLB` form. -/
theorem w508_padeLB_le_log_rat {t : ℚ} (ht : 1 < t) :
    ((w508PadeLB t : ℚ) : ℝ) ≤ Real.log (t : ℝ) := by
  have h := w508_pade_log_lt (t : ℝ) (by exact_mod_cast ht)
  have heq : ((w508PadeLB t : ℚ) : ℝ) = w508PadeFun (t : ℝ) := by
    simp only [w508PadeLB, w508PadeFun]
    push_cast
    ring
  rw [heq]
  exact le_of_lt h

/-- Unconditional `φ(57/50) > 0`. -/
theorem w508_phi57_pos :
    (0 : ℝ) < 4 * (57 / 50) - 17 / 3 + 2 * Real.log (2 / (57 / 50 : ℝ)) := by
  have h := w508_padeLB_le_log_rat (t := 100 / 57) (by norm_num)
  have harg : (((100 / 57 : ℚ)) : ℝ) = (100 / 57 : ℝ) := by norm_num
  rw [harg] at h
  exact w508_phi57_pos_of_pade h

/-- Unconditional `g(57/50) > 0`. -/
theorem w508_g57_pos :
    (0 : ℝ) < (57 / 50) - 2 + (12 / 5) * Real.log (2 / (57 / 50 : ℝ)) := by
  have h := w508_padeLB_le_log_rat (t := 100 / 57) (by norm_num)
  have harg : (((100 / 57 : ℚ)) : ℝ) = (100 / 57 : ℝ) := by norm_num
  rw [harg] at h
  exact w508_g57_pos_of_pade h

/-- Unconditional `h(Imin) > 0`. -/
theorem w508_hImin_pos :
    (0 : ℝ) < 4 * (w508Imin : ℝ) - 29 / 5 + (12 / 5) * Real.log (2 / (w508Imin : ℝ)) :=
  w508_hImin_pos_of_pade (w508_padeLB_le_log_rat (by norm_num [w508Imin]))

/-! ### Monotonicity of the wave4 §6 endpoint functions

Master lemma: `I ↦ A·I + B + c·log(2/I)` is strictly monotone on any convex
`D` where it is positive and `A − c/I > 0` on the interior.  Applied to
`φ` (increasing for `I > 1/2`), `h` (increasing for `I > 3/5`), and `-g`
(increasing for `0 < I < 12/5`). -/

theorem w508_hasDerivAt_log_two_div {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun I : ℝ => Real.log (2 / I)) (-x⁻¹) x := by
  have hdiv : HasDerivAt (fun I : ℝ => 2 / I) (-2 / x ^ 2) x := by
    have h := (hasDerivAt_inv (show x ≠ 0 by linarith)).const_mul (2 : ℝ)
    have he : (2 : ℝ) * (-(x ^ 2)⁻¹) = -2 / x ^ 2 := by
      rw [div_eq_mul_inv]; ring
    rw [he] at h
    exact h
  have hcomp := (Real.hasDerivAt_log (show (2 : ℝ) / x ≠ 0 by positivity)).comp x hdiv
  have he : (2 / x)⁻¹ * (-2 / x ^ 2) = -x⁻¹ := by field_simp
  rw [he] at hcomp
  exact hcomp

theorem w508_hasDerivAt_affine_log {A B c x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun I : ℝ => A * I + B + c * Real.log (2 / I)) (A - c * x⁻¹) x := by
  have hlog := w508_hasDerivAt_log_two_div hx
  have h1 := (hasDerivAt_id x).const_mul A
  have h2 := h1.add_const B
  have h3 := h2.fun_add (hlog.const_mul c)
  have he : A * 1 + c * (-x⁻¹) = A - c * x⁻¹ := by ring
  rw [he] at h3
  exact h3

theorem w508_strictMonoOn_affine_log {A B c : ℝ} {D : Set ℝ} (hD : Convex ℝ D)
    (hDpos : ∀ x ∈ D, 0 < x) (hderiv : ∀ x ∈ interior D, 0 < A - c * x⁻¹) :
    StrictMonoOn (fun I : ℝ => A * I + B + c * Real.log (2 / I)) D := by
  apply strictMonoOn_of_hasDerivWithinAt_pos hD
  · intro x hx
    exact ((w508_hasDerivAt_affine_log (hDpos x hx)).differentiableAt).continuousAt.continuousWithinAt
  · intro x hx
    exact (w508_hasDerivAt_affine_log (hDpos x (interior_subset hx))).hasDerivWithinAt
  · intro x hx
    exact hderiv x hx

/-- `φ` endpoint reduction: `I ≥ 57/50 ⇒ φ(I) > 0`. -/
theorem w508_phi_pos_of_ge {I : ℝ} (hI : 57 / 50 ≤ I) :
    0 < 4 * I - 17 / 3 + 2 * Real.log (2 / I) := by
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
  have hpos := w508_phi57_pos
  linarith

/-- `h` endpoint reduction: `I ≥ Imin ⇒ h(I) > 0`. -/
theorem w508_h_pos_of_ge_Imin {I : ℝ} (hI : (w508Imin : ℝ) ≤ I) :
    0 < 4 * I - 29 / 5 + (12 / 5) * Real.log (2 / I) := by
  have hImin35 : (3 / 5 : ℚ) < w508Imin := by norm_num [w508Imin]
  have hImin35R : (3 / 5 : ℝ) < (w508Imin : ℝ) := by norm_num [w508Imin]
  have hmono : StrictMonoOn (fun J : ℝ => 4 * J + (-29 / 5) + (12 / 5) * Real.log (2 / J))
      (Set.Ici (w508Imin : ℝ)) := by
    apply w508_strictMonoOn_affine_log (convex_Ici _)
    · intro x hx; simp only [Set.mem_Ici] at hx; linarith
    · intro x hx
      rw [interior_Ici] at hx
      have hxI : (w508Imin : ℝ) < x := Set.mem_Ioi.mp hx
      have hx0 : (0 : ℝ) < x := by linarith
      have hlt : (12 / 5 : ℝ) / x < 4 := by
        rw [div_lt_iff₀ hx0]; linarith
      have he : (12 / 5 : ℝ) * x⁻¹ = (12 / 5) / x := by rw [div_eq_mul_inv]; ring
      rw [he]; linarith
  have hle := hmono.monotoneOn (show (w508Imin : ℝ) ∈ Set.Ici (w508Imin : ℝ) by simp)
    (show I ∈ Set.Ici (w508Imin : ℝ) by simp; exact hI) hI
  have hpos := w508_hImin_pos
  linarith

/-- `g` endpoint reduction: `Imin ≤ I ≤ 57/50 ⇒ g(I) > 0` (`g` decreasing). -/
theorem w508_g_pos_of_between {I : ℝ} (hlo : (w508Imin : ℝ) ≤ I) (hhi : I ≤ 57 / 50) :
    0 < I - 2 + (12 / 5) * Real.log (2 / I) := by
  have hmono : StrictMonoOn (fun J : ℝ => (-1) * J + 2 + (-(12 / 5)) * Real.log (2 / J))
      (Set.Icc (w508Imin : ℝ) (57 / 50)) := by
    apply w508_strictMonoOn_affine_log (convex_Icc _ _)
    · intro x hx
      simp only [Set.mem_Icc] at hx
      have hImin0 : (0 : ℚ) < w508Imin := by norm_num [w508Imin]
      have : (0 : ℝ) < (w508Imin : ℝ) := by exact_mod_cast hImin0
      linarith
    · intro x hx
      have hImin0 : (0 : ℚ) < w508Imin := by norm_num [w508Imin]
      have hImin0R : (0 : ℝ) < (w508Imin : ℝ) := by exact_mod_cast hImin0
      have hne : (w508Imin : ℝ) ≠ 57 / 50 := by
        have hlt : w508Imin < 57 / 50 := w508_Imin_lt_57_50
        have : (w508Imin : ℝ) < 57 / 50 := by norm_num [w508Imin]
        exact ne_of_lt this
      rw [interior_Icc] at hx
      simp only [Set.mem_Ioo] at hx
      have hx0 : (0 : ℝ) < x := by linarith [hx.1]
      have hgt : (1 : ℝ) < (12 / 5) / x := by
        rw [lt_div_iff₀ hx0]; linarith [hx.2]
      have he : (-(12 / 5 : ℝ)) * x⁻¹ = -((12 / 5) / x) := by
        rw [div_eq_mul_inv]; ring
      rw [he]; linarith
  have hmemI : I ∈ Set.Icc (w508Imin : ℝ) (57 / 50) := ⟨hlo, hhi⟩
  have hmem57 : (57 / 50 : ℝ) ∈ Set.Icc (w508Imin : ℝ) (57 / 50) := by
    constructor
    · have hlt : w508Imin < 57 / 50 := w508_Imin_lt_57_50
      have : (w508Imin : ℝ) < 57 / 50 := by norm_num [w508Imin]
      linarith
    · exact le_refl _
  have hle := hmono.monotoneOn hmemI hmem57 hhi
  have hpos := w508_g57_pos
  linarith

/-! ## 2b. General-constant lift (71-threshold ready, wave5 #07 T2a)

`w508SlackC C M D = Ψ'_M(D) − 2D + C`.  Project `slack = w508SlackC 24`.
The T2a forms (wave5_07_assembly.md §4) are: (Rmax71) `71 ≤ slack M e`
(i.e. `Ψ' ≥ 2D + 47`), (Rmid71), (margin47).  The lift below is proved for
**general `C` and threshold `T`**, so both instantiate at no extra cost:

`slackC_C (A·p^a) (d·p^i) ≥ G_i · slackC_C A d + H_i · (2d − C·p)`.

Constant-sensitive ancestors (flagged; these do NOT transfer verbatim):
the `+24` in `Slack.slack`; `star_le_25` (`D ≤ 25` base uses `1+D ≥ 2D−24`);
the `D ≤ 12` slices; `w03_ge33_of_slack_neg` (built on those slices);
the wave4 conclusions `slack ≥ 22` (uses `+24`).  Constant-free: the
relaxation truncation (§1), `psi_lift` itself, the log/step-cost algebra
(`w508_log_rho_ge`, `w508_stepcost_sum_le`, Padé). -/

/-- General-grace slack `Ψ'_M(D) − 2D + C` in ℤ. -/
def w508SlackC (C : ℤ) (M D : ℕ) : ℤ := (Psi M (D + 1) : ℤ) - 2 * (D : ℤ) + C

theorem w508SlackC_24 (M D : ℕ) : w508SlackC 24 M D = slack M D := rfl

/-- **(L′⁺) at general constant `C`**: the exact lift inequality. -/
theorem w508_slackC_lift_general {A p a d i : ℕ} (hA : A ≠ 0) (hp : p.Prime)
    (hpA : ¬ p ∣ A) (hi : i ≤ a) (C : ℤ) :
    ((∑ j ∈ Finset.range (i + 1), p ^ j : ℕ) : ℤ) * w508SlackC C A d
      + ((∑ j ∈ Finset.range i, p ^ j : ℕ) : ℤ) * (2 * (d : ℤ) - C * (p : ℤ))
      ≤ w508SlackC C (A * p ^ a) (d * p ^ i) := by
  have hlift := psi_lift A p a d i hA hp hpA hi
  have hliftZ : ((Psi A (d + 1) : ℤ)) * ((∑ j ∈ Finset.range (i + 1), p ^ j : ℕ) : ℤ)
      ≤ (Psi (A * p ^ a) (d * p ^ i + 1) : ℤ) := by exact_mod_cast hlift
  obtain ⟨hG1, hG2⟩ := w508_geom_identities p i
  have hG1Z : ((∑ j ∈ Finset.range (i + 1), p ^ j : ℕ) : ℤ)
      = (p : ℤ) ^ i + ((∑ j ∈ Finset.range i, p ^ j : ℕ) : ℤ) := by exact_mod_cast hG1
  have hG2Z : ((∑ j ∈ Finset.range (i + 1), p ^ j : ℕ) : ℤ)
      = 1 + (p : ℤ) * ((∑ j ∈ Finset.range i, p ^ j : ℕ) : ℤ) := by exact_mod_cast hG2
  have hcastpow : (((d * p ^ i : ℕ)) : ℤ) = (d : ℤ) * (p : ℤ) ^ i := by push_cast; ring
  unfold w508SlackC
  rw [hcastpow]
  have hliftZ2 : ((∑ j ∈ Finset.range (i + 1), p ^ j : ℕ) : ℤ) * (Psi A (d + 1) : ℤ)
      ≤ (Psi (A * p ^ a) (d * p ^ i + 1) : ℤ) := by
    rw [mul_comm]; exact hliftZ
  have heq : ((∑ j ∈ Finset.range (i + 1), p ^ j : ℕ) : ℤ)
        * ((Psi A (d + 1) : ℤ) - 2 * (d : ℤ) + C)
      + ((∑ j ∈ Finset.range i, p ^ j : ℕ) : ℤ) * (2 * (d : ℤ) - C * (p : ℤ))
      = ((∑ j ∈ Finset.range (i + 1), p ^ j : ℕ) : ℤ) * (Psi A (d + 1) : ℤ)
        - 2 * ((d : ℤ) * (p : ℤ) ^ i) + C := by
    linear_combination -2 * (d : ℤ) * hG1Z + C * hG2Z
  rw [heq]
  linarith [hliftZ2]

/-- Threshold form: `T ≤ slackC_C A d` and `C·p ≤ 2d` imply
`G_i · T ≤ slackC_C (A·p^a) (d·p^i)`. -/
theorem w508_slackC_lift_of_ge {A p a d i : ℕ} {C T : ℤ} (hA : A ≠ 0) (hp : p.Prime)
    (hpA : ¬ p ∣ A) (hi : i ≤ a) (hT : T ≤ w508SlackC C A d)
    (hd : C * (p : ℤ) ≤ 2 * (d : ℤ)) :
    ((∑ j ∈ Finset.range (i + 1), p ^ j : ℕ) : ℤ) * T
      ≤ w508SlackC C (A * p ^ a) (d * p ^ i) := by
  have hgen := w508_slackC_lift_general hA hp hpA hi C (A := A) (p := p) (a := a) (d := d) (i := i)
  have hG : (0 : ℤ) ≤ ((∑ j ∈ Finset.range (i + 1), p ^ j : ℕ) : ℤ) := by positivity
  have hH : (0 : ℤ) ≤ ((∑ j ∈ Finset.range i, p ^ j : ℕ) : ℤ) := by positivity
  have hterm : (0 : ℤ) ≤ 2 * (d : ℤ) - C * (p : ℤ) := by linarith
  have h1 : ((∑ j ∈ Finset.range (i + 1), p ^ j : ℕ) : ℤ) * T
      ≤ ((∑ j ∈ Finset.range (i + 1), p ^ j : ℕ) : ℤ) * w508SlackC C A d :=
    mul_le_mul_of_nonneg_left hT hG
  have h2 : (0 : ℤ) ≤ ((∑ j ∈ Finset.range i, p ^ j : ℕ) : ℤ)
      * (2 * (d : ℤ) - C * (p : ℤ)) := mul_nonneg hH hterm
  linarith

/-- Nonnegativity form at general `C` (for `C = 24` this is
`w508_slack_lift_of_ge`; the condition is `d ≥ (C/2)·p`). -/
theorem w508_slackC_lift_nonneg_of_ge {A p a d i : ℕ} {C : ℤ} (hA : A ≠ 0) (hp : p.Prime)
    (hpA : ¬ p ∣ A) (hi : i ≤ a) (hT : 0 ≤ w508SlackC C A d)
    (hd : C * (p : ℤ) ≤ 2 * (d : ℤ)) :
    0 ≤ w508SlackC C (A * p ^ a) (d * p ^ i) := by
  have h := w508_slackC_lift_of_ge hA hp hpA hi hT hd (T := 0) (C := C)
  simpa using h

/-- **71-threshold lift** (T2a (Rmax71) step form): `71 ≤ slack A d` and
`12p ≤ d` imply `71 ≤ slack (A·p^a) (d·p^i)`. -/
theorem w508_slack71_lift {A p a d i : ℕ} (hA : A ≠ 0) (hp : p.Prime)
    (hpA : ¬ p ∣ A) (hi : i ≤ a) (h : 71 ≤ slack A d) (hd : 12 * p ≤ d) :
    71 ≤ slack (A * p ^ a) (d * p ^ i) := by
  have hdZ : (24 : ℤ) * (p : ℤ) ≤ 2 * (d : ℤ) := by
    have hh : ((12 * p : ℕ) : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
    push_cast at hh; linarith
  have hT : (71 : ℤ) ≤ w508SlackC 24 A d := by rw [w508SlackC_24]; exact h
  have hlift := w508_slackC_lift_of_ge hA hp hpA hi hT hdZ (T := 71) (C := 24)
  have hG1nat : 1 ≤ ∑ j ∈ Finset.range (i + 1), p ^ j := by
    have hmem : (0 : ℕ) ∈ Finset.range (i + 1) := Finset.mem_range.mpr (Nat.succ_pos i)
    have hle := Finset.single_le_sum (f := fun j : ℕ => p ^ j) (fun j _ => Nat.zero_le _) hmem
    simpa using hle
  have hG1 : (1 : ℤ) ≤ ((∑ j ∈ Finset.range (i + 1), p ^ j : ℕ) : ℤ) := by exact_mod_cast hG1nat
  have h71 : (71 : ℤ) ≤ ((∑ j ∈ Finset.range (i + 1), p ^ j : ℕ) : ℤ) * 71 := by
    have hnn : (0 : ℤ) ≤ (((∑ j ∈ Finset.range (i + 1), p ^ j : ℕ) : ℤ) - 1) * 71 :=
      mul_nonneg (sub_nonneg.mpr hG1) (by norm_num)
    linarith
  rw [w508SlackC_24] at hlift
  linarith

/-- **Ψ′ ≥ 2D + K lift** (general `K ≥ 0`): if `Ψ'_A(d) ≥ 2d + K` then
`Ψ'_{A·p^a}(d·p^i) ≥ 2(d·p^i) + K` — no `d ≥ 12p` condition (this is the
`C = −K` case of the general lift).  For `K = 47` this is the T2a
`Ψ' ≥ 2D + 47 ⟺ slack ≥ 71` target form. -/
theorem w508_Psi_ge_lift_of_ge_add {A p a d i : ℕ} {K : ℤ} (hK : 0 ≤ K)
    (hA : A ≠ 0) (hp : p.Prime) (hpA : ¬ p ∣ A) (hi : i ≤ a)
    (hbase : 2 * (d : ℤ) + K ≤ (Psi A (d + 1) : ℤ)) :
    2 * ((d * p ^ i : ℕ) : ℤ) + K ≤ (Psi (A * p ^ a) (d * p ^ i + 1) : ℤ) := by
  have hT : (0 : ℤ) ≤ w508SlackC (-K) A d := by
    unfold w508SlackC; linarith
  have hd : (-K) * (p : ℤ) ≤ 2 * (d : ℤ) := by
    have hp0 : (0 : ℤ) ≤ (p : ℤ) := by positivity
    have hd0 : (0 : ℤ) ≤ (d : ℤ) := by positivity
    have hnn : (0 : ℤ) ≤ K * (p : ℤ) := mul_nonneg hK hp0
    linarith
  have h := w508_slackC_lift_nonneg_of_ge hA hp hpA hi hT hd (C := -K)
  unfold w508SlackC at h
  linarith

/-- T2a instantiation `K = 47`: `Ψ'_A(d) ≥ 2d + 47 ⟹ Ψ'_{A·p^a}(d·p^i) ≥ 2(d·p^i) + 47`. -/
theorem w508_Psi_ge_twoD_add_47_lift {A p a d i : ℕ}
    (hA : A ≠ 0) (hp : p.Prime) (hpA : ¬ p ∣ A) (hi : i ≤ a)
    (hbase : 2 * (d : ℤ) + 47 ≤ (Psi A (d + 1) : ℤ)) :
    2 * ((d * p ^ i : ℕ) : ℤ) + 47 ≤ (Psi (A * p ^ a) (d * p ^ i + 1) : ℤ) :=
  w508_Psi_ge_lift_of_ge_add (by norm_num) hA hp hpA hi hbase

end Erdos470
