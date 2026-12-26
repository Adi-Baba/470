import Erdos470.Final
import Erdos470.Base47Prime
import Erdos470.Rmax71
import Erdos470.Cap276
import Erdos470.RmaxLift
import Erdos470.Trichotomy
import Mathlib.Tactic

/-!
# Wave-12 W12-B: H2 `w8FitExc` discharge (βa/βb exceptional fits)

Target (exact, `Final.lean:167` `w8FitExc`):
* βa (`w8BetaA`: `min(v_p,c_p)=(1,0,1,1,1,1,0,0)`, `c=(3,2,1,1,1,1,1,1)`):
  `slack_{Mq}(D) ≥ 77` at every proper `D>47`, `27≤Mq`, `27+2Mq≤σ(Mq)`.
* βb (`w8BetaB`: `min(v_p,c_p)=(3,0,0,1,0,1,1,1)`):
  `slack_{Mq}(D) ≥ 75`, `26≤Mq`, `26+2Mq≤σ(Mq)`.
(`slack = Ψ′−2D+24`, so the slack bounds are `Ψ'_{Mq}(D) ≥ 2D+53` / `+51`.)

Discharged unconditionally here:
* pattern anatomy: `primeFactors M = {3,7,11,13,17}` (βa) / `{3,11,17,19,23}` (βb);
* `I(M) ≤ Ihi` (`17017/8640` βa via exact `3`-factor `4/3`, `7429/3840` βb via
  sentinels; `w508_I_eq_prod` + `w508_sigma_prime_pow_div_le` + `w807_Ihi_a/b`),
  hence `q≤64` (βa) / `q≤29` (βb) (`w807_q_le_64/29`) and explicit prime lists;
* capped classification at `276`: `w508Capped M 276` is one of 8 (βa) / 6 (βb)
  explicit values (exponents `min(v_p,⌊log_p276⌋)`);
* the full `D≤276` slice by kernel `decide` checkers over
  `(D, capped pattern, q)` with `D∣Mc·q ⇒ Ψ'_{Mc}(D)+q·Ψ'_{Mc}(D/q) ≥ 2D+53/51`
  (minima over the enumeration: `94` βa, `120` βb for `Ψ'−2D`; python-verified
  first, then kernel `decide`), transferred to `M` via
  `Psi M (y+1) = Psi (w508Capped M 276) (y+1)` for `y≤276`
  (`w508_dvd_capped_of_dvd_le`) and the exact decompositions
  `slack_mul_prime` / `slack_qe_eq`;
* the general-`C` lift at `K=53/51` (`w508_Psi_ge_lift_of_ge_add`, `C=−53/−51`)
  in cofactor form (`w8_decomp`): lift case reduces to one cofactor base
  inequality;
* excess positivity `E(Mq) ≥ 2` (even, from `w606_excess_pos_of_adm` +
  `even_excessInt`; the sharp `≥27/26` is in the residual, below) and `27≤Mq`.

Residual (one prop, `w12StepCost53`): the `D>276` slack bounds at thr `53/51`
(the wave8-G step-cost/lift/residual assembly at `Ψ'_{Mq}`; the integrated
`w807_delta_split_a/b`, `w807_mu_q*`, `w606_*_quant` numerics are its inputs)
and the sharp excess bounds `≥27/26`. `w12_w8FitExc` proves `w8FitExc` modulo
exactly this prop. No `sorry`, no `native_decide`.
-/

namespace Erdos470

open Finset

set_option maxRecDepth 8192

/-! ## 1. Pattern anatomy -/

/-- Prime with a positive exponent divides: `p ∣ p^(v_p M) ∣ M`. -/
theorem w12_prime_dvd_of_factorization_pos {M p : ℕ} (h : 1 ≤ M.factorization p) :
    p ∣ M :=
  dvd_trans (dvd_pow_self p (by omega)) (Nat.ordProj_dvd M p)

/-- βa exponents: `v_3=1`, `v_5=v_19=v_23=0`, `v_7,v_11,v_13,v_17 ≥ 1`. -/
theorem w12_betaA_exps {M : ℕ} (hβ : w8BetaA M) :
    M.factorization 3 = 1 ∧ M.factorization 5 = 0 ∧ 1 ≤ M.factorization 7 ∧
      1 ≤ M.factorization 11 ∧ 1 ≤ M.factorization 13 ∧ 1 ≤ M.factorization 17 ∧
      M.factorization 19 = 0 ∧ M.factorization 23 = 0 := by
  obtain ⟨h3, h5, h7, h11, h13, h17, h19, h23⟩ := hβ
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega⟩

/-- βb exponents: `v_3≥3`, `v_5=v_7=v_13=0`, `v_11,v_17,v_19,v_23 ≥ 1`. -/
theorem w12_betaB_exps {M : ℕ} (hβ : w8BetaB M) :
    3 ≤ M.factorization 3 ∧ M.factorization 5 = 0 ∧ M.factorization 7 = 0 ∧
      1 ≤ M.factorization 11 ∧ M.factorization 13 = 0 ∧ 1 ≤ M.factorization 17 ∧
      1 ≤ M.factorization 19 ∧ 1 ≤ M.factorization 23 := by
  obtain ⟨h3, h5, h7, h11, h13, h17, h19, h23⟩ := hβ
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega⟩

/-- βa prime support is exactly `{3,7,11,13,17}`. -/
theorem w12_primeFactors_betaA {M : ℕ} (hM : M ≠ 0) (hodd : Odd M)
    (hpmax : w606PmaxLE23 M) (hβ : w8BetaA M) :
    M.primeFactors = {3, 7, 11, 13, 17} := by
  obtain ⟨hv3, hv5, hv7, hv11, hv13, hv17, hv19, hv23⟩ := w12_betaA_exps hβ
  have hdvd3 : 3 ∣ M := w12_prime_dvd_of_factorization_pos (by omega)
  have hdvd7 : 7 ∣ M := w12_prime_dvd_of_factorization_pos hv7
  have hdvd11 : 11 ∣ M := w12_prime_dvd_of_factorization_pos hv11
  have hdvd13 : 13 ∣ M := w12_prime_dvd_of_factorization_pos hv13
  have hdvd17 : 17 ∣ M := w12_prime_dvd_of_factorization_pos hv17
  have hnd5 : ¬ (5 : ℕ) ∣ M := by
    intro hd
    have hpos := (by norm_num : Nat.Prime 5).factorization_pos_of_dvd hM hd
    omega
  have hnd19 : ¬ (19 : ℕ) ∣ M := by
    intro hd
    have hpos := (by norm_num : Nat.Prime 19).factorization_pos_of_dvd hM hd
    omega
  have hnd23 : ¬ (23 : ℕ) ∣ M := by
    intro hd
    have hpos := (by norm_num : Nat.Prime 23).factorization_pos_of_dvd hM hd
    omega
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, hpdvd, -⟩
    have hmem := w7mem_P8 hodd (fun q hq hd => hpmax q hq hd) hp hpdvd
    simp [w7P8] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hpdvd hnd5
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · exact absurd hpdvd hnd19
    · exact absurd hpdvd hnd23
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨by norm_num, hdvd3, hM⟩
    · exact ⟨by norm_num, hdvd7, hM⟩
    · exact ⟨by norm_num, hdvd11, hM⟩
    · exact ⟨by norm_num, hdvd13, hM⟩
    · exact ⟨by norm_num, hdvd17, hM⟩

/-- βb prime support is exactly `{3,11,17,19,23}`. -/
theorem w12_primeFactors_betaB {M : ℕ} (hM : M ≠ 0) (hodd : Odd M)
    (hpmax : w606PmaxLE23 M) (hβ : w8BetaB M) :
    M.primeFactors = {3, 11, 17, 19, 23} := by
  obtain ⟨hv3, hv5, hv7, hv11, hv13, hv17, hv19, hv23⟩ := w12_betaB_exps hβ
  have hdvd3 : 3 ∣ M := w12_prime_dvd_of_factorization_pos (by omega)
  have hdvd11 : 11 ∣ M := w12_prime_dvd_of_factorization_pos hv11
  have hdvd17 : 17 ∣ M := w12_prime_dvd_of_factorization_pos hv17
  have hdvd19 : 19 ∣ M := w12_prime_dvd_of_factorization_pos hv19
  have hdvd23 : 23 ∣ M := w12_prime_dvd_of_factorization_pos hv23
  have hnd5 : ¬ (5 : ℕ) ∣ M := by
    intro hd
    have hpos := (by norm_num : Nat.Prime 5).factorization_pos_of_dvd hM hd
    rw [hv5] at hpos; exact lt_irrefl 0 hpos
  have hnd7 : ¬ (7 : ℕ) ∣ M := by
    intro hd
    have hpos := (by norm_num : Nat.Prime 7).factorization_pos_of_dvd hM hd
    rw [hv7] at hpos; exact lt_irrefl 0 hpos
  have hnd13 : ¬ (13 : ℕ) ∣ M := by
    intro hd
    have hpos := (by norm_num : Nat.Prime 13).factorization_pos_of_dvd hM hd
    rw [hv13] at hpos; exact lt_irrefl 0 hpos
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, hpdvd, -⟩
    have hmem := w7mem_P8 hodd (fun q hq hd => hpmax q hq hd) hp hpdvd
    simp [w7P8] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hpdvd hnd5
    · exact absurd hpdvd hnd7
    · exact Or.inr (Or.inl rfl)
    · exact absurd hpdvd hnd13
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨by norm_num, hdvd3, hM⟩
    · exact ⟨by norm_num, hdvd11, hM⟩
    · exact ⟨by norm_num, hdvd17, hM⟩
    · exact ⟨by norm_num, hdvd19, hM⟩
    · exact ⟨by norm_num, hdvd23, hM⟩

/-! ## 2. `I(M) ≤ Ihi` and the `q` bounds -/

/-- Sentinel product at βa support with the exact `3`-factor: `17017/8640`. -/
theorem w12_prod_betaA :
    ∏ p ∈ ({3, 7, 11, 13, 17} : Finset ℕ),
        (if p = 3 then (4 / 3 : ℚ) else (p : ℚ) / ((p : ℚ) - 1))
      = 17017 / 8640 := by
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton]
  norm_num

/-- `I(M) ≤ 17017/8640` on βa: exact `σ(3¹)/3 = 4/3`, sentinels elsewhere. -/
theorem w12_I_le_betaA {M : ℕ} (hM : M ≠ 0) (hodd : Odd M)
    (hpmax : w606PmaxLE23 M) (hβ : w8BetaA M) : I M ≤ 17017 / 8640 := by
  obtain ⟨hv3, -, -, -, -, -, -, -⟩ := w12_betaA_exps hβ
  have hσ3 : sigma (3 ^ 1) = 4 := by decide
  rw [w508_I_eq_prod hM, w12_primeFactors_betaA hM hodd hpmax hβ]
  refine le_trans ?_ (le_of_eq w12_prod_betaA)
  apply Finset.prod_le_prod
  · intro p _
    positivity
  · intro p hp
    fin_cases hp
    · rw [hv3, hσ3]
      norm_num
    · simpa using w508_sigma_prime_pow_div_le
        (a := M.factorization 7) (by norm_num : Nat.Prime 7)
    · simpa using w508_sigma_prime_pow_div_le
        (a := M.factorization 11) (by norm_num : Nat.Prime 11)
    · simpa using w508_sigma_prime_pow_div_le
        (a := M.factorization 13) (by norm_num : Nat.Prime 13)
    · simpa using w508_sigma_prime_pow_div_le
        (a := M.factorization 17) (by norm_num : Nat.Prime 17)

/-- Sentinel product at βb support: `7429/3840`. -/
theorem w12_prod_betaB :
    ∏ p ∈ ({3, 11, 17, 19, 23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)
      = 7429 / 3840 := by
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton]
  norm_num

/-- `I(M) ≤ 7429/3840` on βb: sentinel at every support prime. -/
theorem w12_I_le_betaB {M : ℕ} (hM : M ≠ 0) (hodd : Odd M)
    (hpmax : w606PmaxLE23 M) (hβ : w8BetaB M) : I M ≤ 7429 / 3840 := by
  rw [w508_I_eq_prod hM, w12_primeFactors_betaB hM hodd hpmax hβ]
  refine le_trans ?_ (le_of_eq w12_prod_betaB)
  apply Finset.prod_le_prod
  · intro p _
    positivity
  · intro p hp
    fin_cases hp
    · exact w508_sigma_prime_pow_div_le (by norm_num : Nat.Prime 3)
    · exact w508_sigma_prime_pow_div_le (by norm_num : Nat.Prime 11)
    · exact w508_sigma_prime_pow_div_le (by norm_num : Nat.Prime 17)
    · exact w508_sigma_prime_pow_div_le (by norm_num : Nat.Prime 19)
    · exact w508_sigma_prime_pow_div_le (by norm_num : Nat.Prime 23)

/-- βa admissible `q`: prime `≤61` outside the support. -/
def w12QsA : List ℕ := [5, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

/-- βb admissible `q`: prime `≤29` outside the support. -/
def w12QsB : List ℕ := [5, 7, 13, 29]

theorem w12_q_mem_betaA {M q : ℕ} (hq : q.Prime) (hqodd : Odd q)
    (hqn : ¬ q ∣ M) (hβ : w8BetaA M) (hqle : q ≤ 64) : q ∈ w12QsA := by
  obtain ⟨hv3, -, hv7, hv11, hv13, hv17, -, -⟩ := w12_betaA_exps hβ
  have hdvd3 : 3 ∣ M := w12_prime_dvd_of_factorization_pos (by omega)
  have hdvd7 : 7 ∣ M := w12_prime_dvd_of_factorization_pos hv7
  have hdvd11 : 11 ∣ M := w12_prime_dvd_of_factorization_pos hv11
  have hdvd13 : 13 ∣ M := w12_prime_dvd_of_factorization_pos hv13
  have hdvd17 : 17 ∣ M := w12_prime_dvd_of_factorization_pos hv17
  have hkey : ∀ x ∈ Finset.range 65, x.Prime → Odd x →
      x ∉ ({3, 7, 11, 13, 17} : Finset ℕ) → x ∈ w12QsA := by decide
  refine hkey q (Finset.mem_range.mpr (by omega)) hq hqodd ?_
  intro hmem
  fin_cases hmem
  · exact hqn hdvd3
  · exact hqn hdvd7
  · exact hqn hdvd11
  · exact hqn hdvd13
  · exact hqn hdvd17

theorem w12_q_mem_betaB {M q : ℕ} (hq : q.Prime) (hqodd : Odd q)
    (hqn : ¬ q ∣ M) (hβ : w8BetaB M) (hqle : q ≤ 29) : q ∈ w12QsB := by
  obtain ⟨hv3, -, -, hv11, -, hv17, hv19, hv23⟩ := w12_betaB_exps hβ
  have hdvd3 : 3 ∣ M := w12_prime_dvd_of_factorization_pos (by omega)
  have hdvd11 : 11 ∣ M := w12_prime_dvd_of_factorization_pos hv11
  have hdvd17 : 17 ∣ M := w12_prime_dvd_of_factorization_pos hv17
  have hdvd19 : 19 ∣ M := w12_prime_dvd_of_factorization_pos hv19
  have hdvd23 : 23 ∣ M := w12_prime_dvd_of_factorization_pos hv23
  have hkey : ∀ x ∈ Finset.range 30, x.Prime → Odd x →
      x ∉ ({3, 11, 17, 19, 23} : Finset ℕ) → x ∈ w12QsB := by decide
  refine hkey q (Finset.mem_range.mpr (by omega)) hq hqodd ?_
  intro hmem
  fin_cases hmem
  · exact hqn hdvd3
  · exact hqn hdvd11
  · exact hqn hdvd17
  · exact hqn hdvd19
  · exact hqn hdvd23

/-! ## 3. Capped patterns at `276` and `Psi` transfer -/

/-- βa capped patterns at `276`: `3·7^a·11^b·13^c·17`, `a,b,c∈{1,2}`. -/
def w12CapsA : List ℕ :=
  [3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 1 * 17 ^ 1, 3 * 7 ^ 2 * 11 ^ 1 * 13 ^ 1 * 17 ^ 1,
   3 * 7 ^ 1 * 11 ^ 2 * 13 ^ 1 * 17 ^ 1, 3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 2 * 17 ^ 1,
   3 * 7 ^ 2 * 11 ^ 2 * 13 ^ 1 * 17 ^ 1, 3 * 7 ^ 2 * 11 ^ 1 * 13 ^ 2 * 17 ^ 1,
   3 * 7 ^ 1 * 11 ^ 2 * 13 ^ 2 * 17 ^ 1, 3 * 7 ^ 2 * 11 ^ 2 * 13 ^ 2 * 17 ^ 1]

/-- βb capped patterns at `276`: `3^a·11^b·17·19·23`, `a∈{3,4,5}`, `b∈{1,2}`. -/
def w12CapsB : List ℕ :=
  [3 ^ 3 * 11 ^ 1 * 17 * 19 * 23, 3 ^ 3 * 11 ^ 2 * 17 * 19 * 23,
   3 ^ 4 * 11 ^ 1 * 17 * 19 * 23, 3 ^ 4 * 11 ^ 2 * 17 * 19 * 23,
   3 ^ 5 * 11 ^ 1 * 17 * 19 * 23, 3 ^ 5 * 11 ^ 2 * 17 * 19 * 23]

/-- All capped patterns are nonzero. -/
theorem w12_capsA_ne_zero : ∀ x ∈ w12CapsA, x ≠ 0 := by decide

theorem w12_capsB_ne_zero : ∀ x ∈ w12CapsB, x ≠ 0 := by decide

/-- `Ψ'_M(y)` for `y ≤ 276` equals `Ψ'` of the `276`-capped pattern. -/
theorem w12_Psi_eq_capped276 {M y : ℕ} (hM : M ≠ 0) (hy : y ≤ 276) :
    Psi M (y + 1) = Psi (w508Capped M 276) (y + 1) := by
  rw [Psi_eq_sum_filter M y, Psi_eq_sum_filter (w508Capped M 276) y]
  have hcap0 : w508Capped M 276 ≠ 0 := w508Capped_ne_zero hM
  have hset : M.divisors.filter (fun e => e ≤ y)
      = (w508Capped M 276).divisors.filter (fun e => e ≤ y) := by
    ext e
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨heM, -⟩, heD⟩
      have he0 : 0 < e := Nat.pos_of_dvd_of_pos heM (Nat.pos_of_ne_zero hM)
      exact ⟨⟨w508_dvd_capped_of_dvd_le hM he0 heM (le_trans heD hy), hcap0⟩, heD⟩
    · rintro ⟨⟨heCap, -⟩, heD⟩
      exact ⟨⟨dvd_trans heCap (w508Capped_dvd M 276), hM⟩, heD⟩
  rw [hset]

/-- Support of the capped factorization lies in `w7P8`. -/
theorem w12_capped_support_subset {M : ℕ} (hodd : Odd M)
    (hpmax : w606PmaxLE23 M) :
    (w508CappedFactorization M 276).support ⊆ w7P8.toFinset := by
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

/-- `w7P8` as an explicit finset. -/
theorem w12_P8_toFinset :
    w7P8.toFinset = ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) := by decide

/-- βa: `w508Capped M 276` is one of the 8 explicit patterns. -/
theorem w12_capped_mem_betaA {M : ℕ} (_hM : M ≠ 0) (hodd : Odd M)
    (hpmax : w606PmaxLE23 M) (hβ : w8BetaA M) :
    w508Capped M 276 ∈ w12CapsA := by
  obtain ⟨hv3, hv5, hv7, hv11, hv13, hv17, hv19, hv23⟩ := w12_betaA_exps hβ
  have hprod := Finsupp.prod_of_support_subset (w508CappedFactorization M 276)
    (w12_capped_support_subset hodd hpmax) (fun p e => p ^ e) (fun i _ => by simp)
  have he3 : min (M.factorization 3) (w508CapExp 3 276) = 1 := by
    rw [hv3]; decide
  have he5 : min (M.factorization 5) (w508CapExp 5 276) = 0 := by
    rw [hv5]; decide
  have he17 : min (M.factorization 17) (w508CapExp 17 276) = 1 := by
    have hlog : w508CapExp 17 276 = 1 := by decide
    rw [hlog, Nat.min_eq_right (by omega)]
  have he19 : min (M.factorization 19) (w508CapExp 19 276) = 0 := by
    rw [hv19]; decide
  have he23 : min (M.factorization 23) (w508CapExp 23 276) = 0 := by
    rw [hv23]; decide
  have he7 : min (M.factorization 7) (w508CapExp 7 276) = 1 ∨
      min (M.factorization 7) (w508CapExp 7 276) = 2 := by
    have hlog : w508CapExp 7 276 = 2 := by decide
    rw [hlog]; omega
  have he11 : min (M.factorization 11) (w508CapExp 11 276) = 1 ∨
      min (M.factorization 11) (w508CapExp 11 276) = 2 := by
    have hlog : w508CapExp 11 276 = 2 := by decide
    rw [hlog]; omega
  have he13 : min (M.factorization 13) (w508CapExp 13 276) = 1 ∨
      min (M.factorization 13) (w508CapExp 13 276) = 2 := by
    have hlog : w508CapExp 13 276 = 2 := by decide
    rw [hlog]; omega
  unfold w508Capped
  rw [hprod]
  simp only [w508CappedFactorization_apply]
  rw [w12_P8_toFinset, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  rcases he7 with h7 | h7 <;> rcases he11 with h11 | h11 <;>
    rcases he13 with h13 | h13 <;>
    rw [he3, he5, he17, he19, he23, h7, h11, h13] <;> decide

/-- βb: `w508Capped M 276` is one of the 6 explicit patterns. -/
theorem w12_capped_mem_betaB {M : ℕ} (_hM : M ≠ 0) (hodd : Odd M)
    (hpmax : w606PmaxLE23 M) (hβ : w8BetaB M) :
    w508Capped M 276 ∈ w12CapsB := by
  obtain ⟨hv3, hv5, hv7, hv11, hv13, hv17, hv19, hv23⟩ := w12_betaB_exps hβ
  have hprod := Finsupp.prod_of_support_subset (w508CappedFactorization M 276)
    (w12_capped_support_subset hodd hpmax) (fun p e => p ^ e) (fun i _ => by simp)
  have he5 : min (M.factorization 5) (w508CapExp 5 276) = 0 := by
    rw [hv5]; decide
  have he7 : min (M.factorization 7) (w508CapExp 7 276) = 0 := by
    rw [hv7]; decide
  have he13 : min (M.factorization 13) (w508CapExp 13 276) = 0 := by
    rw [hv13]; decide
  have he17 : min (M.factorization 17) (w508CapExp 17 276) = 1 := by
    have hlog : w508CapExp 17 276 = 1 := by decide
    rw [hlog, Nat.min_eq_right (by omega)]
  have he19 : min (M.factorization 19) (w508CapExp 19 276) = 1 := by
    have hlog : w508CapExp 19 276 = 1 := by decide
    rw [hlog, Nat.min_eq_right (by omega)]
  have he23 : min (M.factorization 23) (w508CapExp 23 276) = 1 := by
    have hlog : w508CapExp 23 276 = 1 := by decide
    rw [hlog, Nat.min_eq_right (by omega)]
  have he3 : min (M.factorization 3) (w508CapExp 3 276) = 3 ∨
      min (M.factorization 3) (w508CapExp 3 276) = 4 ∨
      min (M.factorization 3) (w508CapExp 3 276) = 5 := by
    have hlog : w508CapExp 3 276 = 5 := by decide
    rw [hlog]; omega
  have he11 : min (M.factorization 11) (w508CapExp 11 276) = 1 ∨
      min (M.factorization 11) (w508CapExp 11 276) = 2 := by
    have hlog : w508CapExp 11 276 = 2 := by decide
    rw [hlog]; omega
  unfold w508Capped
  rw [hprod]
  simp only [w508CappedFactorization_apply]
  rw [w12_P8_toFinset, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  rcases he3 with h3 | h3 | h3 <;> rcases he11 with h11 | h11 <;>
    rw [he5, he7, he13, he17, he19, he23, h3, h11] <;> decide

/-! ## 4. The `D ≤ 276` checkers (kernel `decide`) -/

/-- βa checker at thr `53`: every `(D, Mc, q)` with `47<D≤276`, `D∣Mc·q` has
`Ψ'_{Mc}(D) + q·Ψ'_{Mc}(D/q) ≥ 2D+53` (`w7PsiComp` = computable `Ψ'`). -/
def w12CheckA276 : Bool :=
  (List.range 277).all fun D => w12CapsA.all fun Mc => w12QsA.all fun q =>
    !(decide (47 < D)) || !(decide (D ∣ Mc * q)) ||
      decide (2 * D + 53 ≤ w7PsiComp D Mc + q * w7PsiComp (D / q) Mc)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6400000 in
theorem w12CheckA276_true : w12CheckA276 = true := by decide

/-- βb checker at thr `51`. -/
def w12CheckB276 : Bool :=
  (List.range 277).all fun D => w12CapsB.all fun Mc => w12QsB.all fun q =>
    !(decide (47 < D)) || !(decide (D ∣ Mc * q)) ||
      decide (2 * D + 51 ≤ w7PsiComp D Mc + q * w7PsiComp (D / q) Mc)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6400000 in
theorem w12CheckB276_true : w12CheckB276 = true := by decide

theorem w12_checkA {D Mc q : ℕ} (hD : D ∈ List.range 277)
    (hMc : Mc ∈ w12CapsA) (hq : q ∈ w12QsA) (h47 : 47 < D)
    (hdvd : D ∣ Mc * q) :
    2 * D + 53 ≤ w7PsiComp D Mc + q * w7PsiComp (D / q) Mc := by
  have hall := (List.all_eq_true.mp w12CheckA276_true) D hD
  have hall2 := (List.all_eq_true.mp hall) Mc hMc
  have hall3 := (List.all_eq_true.mp hall2) q hq
  by_cases hR : 2 * D + 53 ≤ w7PsiComp D Mc + q * w7PsiComp (D / q) Mc
  · exact hR
  · exfalso
    simp [h47, hdvd, hR] at hall3

theorem w12_checkB {D Mc q : ℕ} (hD : D ∈ List.range 277)
    (hMc : Mc ∈ w12CapsB) (hq : q ∈ w12QsB) (h47 : 47 < D)
    (hdvd : D ∣ Mc * q) :
    2 * D + 51 ≤ w7PsiComp D Mc + q * w7PsiComp (D / q) Mc := by
  have hall := (List.all_eq_true.mp w12CheckB276_true) D hD
  have hall2 := (List.all_eq_true.mp hall) Mc hMc
  have hall3 := (List.all_eq_true.mp hall2) q hq
  by_cases hR : 2 * D + 51 ≤ w7PsiComp D Mc + q * w7PsiComp (D / q) Mc
  · exact hR
  · exfalso
    simp [h47, hdvd, hR] at hall3

/-! ## 5. The `D ≤ 276` slack slices -/

/-- βa, `D ≤ 276`: `slack_{Mq}(D) ≥ 77` at every proper `D>47`. -/
theorem w12_slack77_of_le_276 {M q D : ℕ} (hadm : w606Adm M q)
    (hpmax : w606PmaxLE23 M) (hβ : w8BetaA M)
    (hDprop : D ∈ (M * q).properDivisors) (h47 : 47 < D) (h276 : D ≤ 276) :
    (77 : ℤ) ≤ slack (M * q) D := by
  obtain ⟨hq, hqn, hqodd, hM0, hModd, -, hIlo, -⟩ := hadm
  have hM : M ≠ 0 := Nat.ne_of_gt hM0
  have hq64 : q ≤ 64 :=
    w807_q_le_64 (lt_of_lt_of_le hIlo (w12_I_le_betaA hM hModd hpmax hβ))
  have hqmem : q ∈ w12QsA := w12_q_mem_betaA hq hqodd hqn hβ hq64
  have hMc : w508Capped M 276 ∈ w12CapsA :=
    w12_capped_mem_betaA hM hModd hpmax hβ
  have hMc0 : w508Capped M 276 ≠ 0 := w508Capped_ne_zero hM
  obtain ⟨hDdvd, -⟩ := Nat.mem_properDivisors.mp hDprop
  have hDrange : D ∈ List.range 277 := List.mem_range.mpr (by omega)
  have hPsiq : ∀ y : ℕ, y ≤ 276 →
      (Psi M (y + 1) : ℤ) = (Psi (w508Capped M 276) (y + 1) : ℤ) := by
    intro y hy
    exact_mod_cast w12_Psi_eq_capped276 hM hy
  rcases dvd_mul_prime_split hq hqn hDdvd with hDM | ⟨e, heM, rfl⟩
  · have hDMc : D ∣ w508Capped M 276 :=
      w508_dvd_capped_of_dvd_le hM (by omega) hDM h276
    have hcheck := w12_checkA hDrange hMc hqmem h47
      (dvd_trans hDMc (dvd_mul_right _ _))
    rw [w7PsiComp_eq hMc0, w7PsiComp_eq hMc0] at hcheck
    have hcheckZ : ((2 * D + 53 : ℕ) : ℤ) ≤ (Psi (w508Capped M 276) (D + 1) : ℤ)
        + (q : ℤ) * (Psi (w508Capped M 276) (D / q + 1) : ℤ) := by
      exact_mod_cast hcheck
    rw [slack_mul_prime hq hqn hM D]
    unfold slack
    rw [hPsiq D h276, hPsiq (D / q) (le_trans (Nat.div_le_self D q) h276)]
    push_cast at hcheckZ
    linarith [hcheckZ]
  · have he276 : e ≤ 276 := by
      have h1 : e ≤ q * e := by
        conv_lhs => rw [← one_mul e]
        exact Nat.mul_le_mul hq.pos (le_refl e)
      omega
    have heMc : e ∣ w508Capped M 276 :=
      w508_dvd_capped_of_dvd_le hM (by
        rcases Nat.eq_zero_or_pos e with h0 | hpos
        · subst h0; simp at heM; omega
        · exact hpos) heM he276
    have hdvdMcq : q * e ∣ w508Capped M 276 * q := by
      have h1 := Nat.mul_dvd_mul (dvd_refl q) heMc
      rwa [Nat.mul_comm q (w508Capped M 276)] at h1
    have hcheck := w12_checkA hDrange hMc hqmem h47 hdvdMcq
    rw [w7PsiComp_eq hMc0, w7PsiComp_eq hMc0] at hcheck
    have hdiv : q * e / q = e := by
      rw [Nat.mul_comm q e]; exact Nat.mul_div_cancel e hq.pos
    rw [hdiv] at hcheck
    have hcheckZ : 2 * ((q * e : ℕ) : ℤ) + 53
        ≤ (Psi (w508Capped M 276) (q * e + 1) : ℤ)
          + (q : ℤ) * (Psi (w508Capped M 276) (e + 1) : ℤ) := by
      exact_mod_cast hcheck
    have hgoal := slack_qe_eq (e := e) hq hqn hM e
    rw [hPsiq (q * e) h276, hPsiq e he276] at hgoal
    omega

/-- βb, `D ≤ 276`: `slack_{Mq}(D) ≥ 75` at every proper `D>47`. -/
theorem w12_slack75_of_le_276 {M q D : ℕ} (hadm : w606Adm M q)
    (hpmax : w606PmaxLE23 M) (hβ : w8BetaB M)
    (hDprop : D ∈ (M * q).properDivisors) (h47 : 47 < D) (h276 : D ≤ 276) :
    (75 : ℤ) ≤ slack (M * q) D := by
  obtain ⟨hq, hqn, hqodd, hM0, hModd, -, hIlo, -⟩ := hadm
  have hM : M ≠ 0 := Nat.ne_of_gt hM0
  have hq29 : q ≤ 29 :=
    w807_q_le_29 (lt_of_lt_of_le hIlo (w12_I_le_betaB hM hModd hpmax hβ))
  have hqmem : q ∈ w12QsB := w12_q_mem_betaB hq hqodd hqn hβ hq29
  have hMc : w508Capped M 276 ∈ w12CapsB :=
    w12_capped_mem_betaB hM hModd hpmax hβ
  have hMc0 : w508Capped M 276 ≠ 0 := w508Capped_ne_zero hM
  obtain ⟨hDdvd, -⟩ := Nat.mem_properDivisors.mp hDprop
  have hDrange : D ∈ List.range 277 := List.mem_range.mpr (by omega)
  have hPsiq : ∀ y : ℕ, y ≤ 276 →
      (Psi M (y + 1) : ℤ) = (Psi (w508Capped M 276) (y + 1) : ℤ) := by
    intro y hy
    exact_mod_cast w12_Psi_eq_capped276 hM hy
  rcases dvd_mul_prime_split hq hqn hDdvd with hDM | ⟨e, heM, rfl⟩
  · have hDMc : D ∣ w508Capped M 276 :=
      w508_dvd_capped_of_dvd_le hM (by omega) hDM h276
    have hcheck := w12_checkB hDrange hMc hqmem h47
      (dvd_trans hDMc (dvd_mul_right _ _))
    rw [w7PsiComp_eq hMc0, w7PsiComp_eq hMc0] at hcheck
    have hcheckZ : ((2 * D + 51 : ℕ) : ℤ) ≤ (Psi (w508Capped M 276) (D + 1) : ℤ)
        + (q : ℤ) * (Psi (w508Capped M 276) (D / q + 1) : ℤ) := by
      exact_mod_cast hcheck
    rw [slack_mul_prime hq hqn hM D]
    unfold slack
    rw [hPsiq D h276, hPsiq (D / q) (le_trans (Nat.div_le_self D q) h276)]
    push_cast at hcheckZ
    linarith [hcheckZ]
  · have he276 : e ≤ 276 := by
      have h1 : e ≤ q * e := by
        conv_lhs => rw [← one_mul e]
        exact Nat.mul_le_mul hq.pos (le_refl e)
      omega
    have heMc : e ∣ w508Capped M 276 :=
      w508_dvd_capped_of_dvd_le hM (by
        rcases Nat.eq_zero_or_pos e with h0 | hpos
        · subst h0; simp at heM; omega
        · exact hpos) heM he276
    have hdvdMcq : q * e ∣ w508Capped M 276 * q := by
      have h1 := Nat.mul_dvd_mul (dvd_refl q) heMc
      rwa [Nat.mul_comm q (w508Capped M 276)] at h1
    have hcheck := w12_checkB hDrange hMc hqmem h47 hdvdMcq
    rw [w7PsiComp_eq hMc0, w7PsiComp_eq hMc0] at hcheck
    have hdiv : q * e / q = e := by
      rw [Nat.mul_comm q e]; exact Nat.mul_div_cancel e hq.pos
    rw [hdiv] at hcheck
    have hcheckZ : 2 * ((q * e : ℕ) : ℤ) + 51
        ≤ (Psi (w508Capped M 276) (q * e + 1) : ℤ)
          + (q : ℤ) * (Psi (w508Capped M 276) (e + 1) : ℤ) := by
      exact_mod_cast hcheck
    have hgoal := slack_qe_eq (e := e) hq hqn hM e
    rw [hPsiq (q * e) h276, hPsiq e he276] at hgoal
    omega

/-! ## 6. Lift components at thr `53/51` (general-`C` lift, cofactor form) -/

/-- Lift at `K=53` (`C=−53`): `Ψ'_A(d) ≥ 2d+53 ⟹ Ψ'_{A·p^a}(d·p^i) ≥ 2(d·p^i)+53`. -/
theorem w12_psi53_lift {A p a d i : ℕ} (hA : A ≠ 0) (hp : p.Prime)
    (hpA : ¬ p ∣ A) (hi : i ≤ a)
    (hbase : 2 * (d : ℤ) + 53 ≤ (Psi A (d + 1) : ℤ)) :
    2 * ((d * p ^ i : ℕ) : ℤ) + 53 ≤ (Psi (A * p ^ a) (d * p ^ i + 1) : ℤ) :=
  w508_Psi_ge_lift_of_ge_add (by norm_num) hA hp hpA hi hbase

/-- Lift at `K=51` (`C=−51`). -/
theorem w12_psi51_lift {A p a d i : ℕ} (hA : A ≠ 0) (hp : p.Prime)
    (hpA : ¬ p ∣ A) (hi : i ≤ a)
    (hbase : 2 * (d : ℤ) + 51 ≤ (Psi A (d + 1) : ℤ)) :
    2 * ((d * p ^ i : ℕ) : ℤ) + 51 ≤ (Psi (A * p ^ a) (d * p ^ i + 1) : ℤ) :=
  w508_Psi_ge_lift_of_ge_add (by norm_num) hA hp hpA hi hbase

/-- Lift case at thr `53`, cofactor form: if for some prime `p∣N` the
cofactor base `Ψ'_{A_p}(d_p) ≥ 2·d_p+53` holds (`A_p=w8Cofactor N p`,
`d_p=w8Cofactor D p`), then `slack N D ≥ 77`. -/
theorem w12_slack77_of_lift_base {N D p : ℕ} (hN : N ≠ 0) (hD0 : D ≠ 0)
    (hp : p.Prime) (hDN : D ∣ N)
    (hbase : 2 * ((w8Cofactor D p : ℕ) : ℤ) + 53
      ≤ (Psi (w8Cofactor N p) (w8Cofactor D p + 1) : ℤ)) :
    (77 : ℤ) ≤ slack N D := by
  obtain ⟨A, a, d, i, hA, hpA, hNeq, hDeq, hia, hdEq, hAEq⟩ :=
    w8_decomp hN hD0 hp hDN
  rw [← hdEq, ← hAEq] at hbase
  have h := w12_psi53_lift hA hp hpA hia hbase
  rw [hNeq, hDeq]
  unfold slack
  push_cast at h ⊢
  linarith

/-- Lift case at thr `51`, cofactor form: `slack N D ≥ 75`. -/
theorem w12_slack75_of_lift_base {N D p : ℕ} (hN : N ≠ 0) (hD0 : D ≠ 0)
    (hp : p.Prime) (hDN : D ∣ N)
    (hbase : 2 * ((w8Cofactor D p : ℕ) : ℤ) + 51
      ≤ (Psi (w8Cofactor N p) (w8Cofactor D p + 1) : ℤ)) :
    (75 : ℤ) ≤ slack N D := by
  obtain ⟨A, a, d, i, hA, hpA, hNeq, hDeq, hia, hdEq, hAEq⟩ :=
    w8_decomp hN hD0 hp hDN
  rw [← hdEq, ← hAEq] at hbase
  have h := w12_psi51_lift hA hp hpA hia hbase
  rw [hNeq, hDeq]
  unfold slack
  push_cast at h ⊢
  linarith

/-! ## 7. Excess positivity (sharp `27/26` in the residual) and size -/

/-- Excess `E(Mq) = σ(Mq)−2Mq ≥ 2` for every admissible pair (positive and
even). The sharp pattern bounds `≥27` (βa) / `≥26` (βb) are the third/fourth
components of `w12StepCost53`. -/
theorem w12_excess_ge_two {M q : ℕ} (hadm : w606Adm M q) :
    2 + 2 * (M * q) ≤ sigma (M * q) := by
  have hadm2 := hadm
  obtain ⟨hq, hqn, hqodd, -, -, -, -, -⟩ := hadm2
  have hpos := w606_excess_pos_of_adm hadm
  have heven := even_excessInt hq hqodd hqn
  have heq := excessInt_eq hq hqn
  obtain ⟨k, hk⟩ := heven
  push_cast at heq
  have hz : (2 : ℤ) ≤ (sigma (M * q) : ℤ) - 2 * ((M : ℤ) * (q : ℤ)) := by
    omega
  have hz2 : ((2 + 2 * (M * q) : ℕ) : ℤ) ≤ (sigma (M * q) : ℤ) := by
    push_cast
    linarith [hz]
  exact_mod_cast hz2

/-- βa size: `27 ≤ M·q` (in fact `21·3 ≤ M·q`). -/
theorem w12_Mq_ge_27_betaA {M q : ℕ} (hq : q.Prime) (hqodd : Odd q)
    (hM0 : 0 < M) (hβ : w8BetaA M) : 27 ≤ M * q := by
  obtain ⟨hv3, -, hv7, -, -, -, -, -⟩ := w12_betaA_exps hβ
  have hdvd3 : 3 ∣ M := w12_prime_dvd_of_factorization_pos (by omega)
  have hdvd7 : 7 ∣ M := w12_prime_dvd_of_factorization_pos hv7
  have h21 : 3 * 7 ∣ M :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hdvd3 hdvd7
  have hM21 : 21 ≤ M := Nat.le_of_dvd hM0 h21
  have hq3 : 3 ≤ q := w8_prime_ge_three hq hqodd
  have h := Nat.mul_le_mul hM21 hq3
  omega

/-- βb size: `26 ≤ M·q` (in fact `187·3 ≤ M·q`). -/
theorem w12_Mq_ge_26_betaB {M q : ℕ} (hq : q.Prime) (hqodd : Odd q)
    (hM0 : 0 < M) (hβ : w8BetaB M) : 26 ≤ M * q := by
  obtain ⟨hv3, -, -, hv11, -, hv17, -, -⟩ := w12_betaB_exps hβ
  have hdvd11 : 11 ∣ M := w12_prime_dvd_of_factorization_pos hv11
  have hdvd17 : 17 ∣ M := w12_prime_dvd_of_factorization_pos hv17
  have h187 : 11 * 17 ∣ M :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hdvd11 hdvd17
  have hM187 : 187 ≤ M := Nat.le_of_dvd hM0 h187
  have hq3 : 3 ≤ q := w8_prime_ge_three hq hqodd
  have h := Nat.mul_le_mul hM187 hq3
  omega

/-! ## 8. The residual step-cost proposition and the discharge -/

/-- **Step-cost residual at thr `53/51`** (the remaining wave12-B gap, one prop):
1. βa `D>276` slack bound `≥77` (`Ψ'_{Mq}(D) ≥ 2D+53`); its proof is the
   thr-`53` step-cost assembly (lift case: `w12_slack77_of_lift_base` above
   reduces it to the cofactor base `Ψ'_{A_p}(d_p) ≥ 2d_p+53` at `d_p<12p`;
   residual case: `σ(D)` analysis at `Δ≥2202` via `w807_delta_split_a` and the
   `w807_mu_q19/23/29/31`, `w606_phi57_quant`/`w606_g57_quant`/`w606_hImin_quant`
   endpoints, with the `D≤10^8` range by the pattern-DFS/checker method of §4
   extended beyond `276`).
2. βb analogue at `≥75` (`51`, `w807_delta_split_b` `Δ≥2122`).
3./4. Sharp excess bounds `E(Mq) ≥ 27` (βa) / `26` (βb)
   (discreteness of `E=(q+1)σ(M)−2Mq` over pattern exponent vectors; only
   `E≥2` is proved above). -/
def w12StepCost53 : Prop :=
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaA M →
    ∀ D ∈ (M * q).properDivisors, 47 < D → 276 < D →
      (77 : ℤ) ≤ slack (M * q) D) ∧
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaB M →
    ∀ D ∈ (M * q).properDivisors, 47 < D → 276 < D →
      (75 : ℤ) ≤ slack (M * q) D) ∧
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaA M →
    27 + 2 * (M * q) ≤ sigma (M * q)) ∧
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaB M →
    26 + 2 * (M * q) ≤ sigma (M * q))

/-- **`w8FitExc` modulo `w12StepCost53`**: `D≤276` by §5, `D>276` and the sharp
excess bounds by the residual prop; sizes by §7. -/
theorem w12_w8FitExc (hStep : w12StepCost53) : w8FitExc := by
  refine ⟨fun M q hadm hpmax hβ =>
    ⟨fun D hD h47 => by
      by_cases h276 : D ≤ 276
      · exact w12_slack77_of_le_276 hadm hpmax hβ hD h47 h276
      · exact hStep.1 M q hadm hpmax hβ D hD h47 (by omega),
     w12_Mq_ge_27_betaA hadm.1 hadm.2.2.1 hadm.2.2.2.1 hβ,
     hStep.2.2.1 M q hadm hpmax hβ⟩,
  fun M q hadm hpmax hβ =>
    ⟨fun D hD h47 => by
      by_cases h276 : D ≤ 276
      · exact w12_slack75_of_le_276 hadm hpmax hβ hD h47 h276
      · exact hStep.2.1 M q hadm hpmax hβ D hD h47 (by omega),
     w12_Mq_ge_26_betaB hadm.1 hadm.2.2.1 hadm.2.2.2.1 hβ,
     hStep.2.2.2 M q hadm hpmax hβ⟩⟩

end Erdos470
/- Axiom audit (agent wave12_02_fitexc_alt): main theorems standard-3, checkers propext only. -/
