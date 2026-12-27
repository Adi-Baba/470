import Erdos470.StepCost53d
import Erdos470.StepCost53f1
import Erdos470.StepCost53f2
import Erdos470.StepCost53f3
import Erdos470.StepCost53f4
import Erdos470.StepCost53f5
import Erdos470.StepCost53f6
import Erdos470.StepCost53f7
import Erdos470.StepCost53f8
import Erdos470.StepCost53h0
import Mathlib.Tactic

/-!
# Wave18-16 (H2 Phase 8, claim D): `w17DeltaWindowQ` attack component

Split (exact): `w17DeltaWindowQ` (StepCost53c:104) has `100000000 < D` built in,
so the `D > 10^8` part is the whole Prop. The `D ≤ 10^8` window instances are
outside the Prop; for `276 < D ≤ 10^8` their slack conclusion follows from
`w16MidCheckerA/B` (StepCost53b:402/411) via `w16_mid_slack77/75_of_checker`
(53b:421/485) — proved below as `w17_windowQ_exact_split`. `D ≤ 276` is
covered by neither (integrated FitExcAlt slices, not this Prop).

Proved here:
1. `w18_descent_q`: q-adic descent. `D ∣ M*q`, `q` prime, `q ∤ M`, `q ∣ D`
   force `v_q(D) = 1`, i.e. `D = q*D'` with `D' ∣ M`, `q ∤ D'`, and
   `σ(D) = (q+1)σ(D')` (so `I(D') ≤ I(M) < 2` by `w17_I_le_of_dvd`, 53c:54).
2. `w18_grid_excl_of_thresholds`: analytic (non-enumerative) exclusion engine.
   If every single-coordinate corner tuple (all exponents 1 except `p` raised
   to `t p`) has `E > K` (norm_num certs) and `q * ∏ p^(t p - 1) ≤ 10^8`, then
   no `D'` with support `S` has `E(D') ∈ [0,K]` and `q*D' > 10^8`. Proof uses
   only coordwise monotonicity of `I` (`w17_factor_mono`, 53c:41) and of `D'`.
3. `w18_prod_one_sub_le` / `w18_one_sub_prod_le`: second-order face bounds
   `1 - Σu ≤ ∏(1-u) ≤ 1 - Σu + (Σu)²/2` (pair terms), and
   `w18_window_sum_bounds`: window `E ∈ [0,K]` pins `Σ_p p^{-(e_p+1)}`
   between the threshold and `threshold + (Σ)²/2`-type bounds (δ-form in md).
4. Two grid combos closed unconditionally by (2): βa `({3,7,11},5)` and
   βa full-support `q=19` (thresholds all `t=2`; size certs `1155`, `969969`).
5. Assembly `w17DeltaWindowQ_of_grid`: the integrated f1–f8 chunk theorems
   (`w18_windowQ_betaA_q5/q19_23/q29_31/q37_41/q43_47/q53_61`,
   `w18_windowQ_betaB_5_7/_13_29`) chained over `q ∈ w12QsA/B`
   (`w20_q_mem_betaA/B`, StepCost53h0:977/1015), modulo exactly the two grid
   residuals `w19GridResidualA` (f1:23) and `w19GridResidualB_f7` (f7:23).

Remaining grid debt after (4): 21 of 23 combos (12 βa, 9 βb), each now a
`Σ`-interval exclusion via (3) inside its LB/cap box (see wave18_16_windowq.md).
No D-enumeration, no evaluation, no `decide` over exponent grids in Lean
(`decide` only on literal Finset membership side-goals, f-file pattern).
-/

namespace Erdos470

open Finset

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

/-- q-adic descent for the window: `v_q(D) = 1` forced by `D ∣ M*q`, `q ∤ M`. -/
theorem w18_descent_q {M q D : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ M) (hD0 : D ≠ 0)
    (hqD : q ∣ D) (hDMq : D ∣ M * q) :
    ∃ D', D = q * D' ∧ D' ∣ M ∧ ¬ q ∣ D' ∧ D' ≠ 0 ∧ sigma D = (q + 1) * sigma D' := by
  obtain ⟨D', rfl⟩ := hqD
  have hD'M : D' ∣ M := by
    obtain ⟨k, hk⟩ := hDMq
    refine ⟨k, Nat.mul_left_cancel hq.pos ?_⟩
    rw [mul_comm q M, hk]
    ring
  have hqnD' : ¬ q ∣ D' := fun h => hqn (dvd_trans h hD'M)
  have hD'0 : D' ≠ 0 := by
    intro h0
    apply hD0
    rw [h0]
    simp
  have hcop : Nat.Coprime q D' := (Nat.Prime.coprime_iff_not_dvd hq).mpr hqnD'
  refine ⟨D', rfl, hD'M, hqnD', hD'0, ?_⟩
  rw [sigma_mul_of_coprime hcop, sigma_prime q hq]

/-- Window bounds on `D = q*D'` transfer to `E(D') ∈ [0,K]` (ℚ form). -/
theorem w18_E_of_window {q D D' K : ℕ} (hDeq : D = q * D')
    (hσeq : sigma D = (q + 1) * sigma D') (hge : 2 * D ≤ sigma D)
    (hle : sigma D ≤ 2 * D + K) :
    (0 : ℚ) ≤ ((q : ℚ) + 1) * (sigma D' : ℚ) - 2 * (q : ℚ) * (D' : ℚ) ∧
    ((q : ℚ) + 1) * (sigma D' : ℚ) - 2 * (q : ℚ) * (D' : ℚ) ≤ (K : ℚ) := by
  have hσQ : (sigma D : ℚ) = ((q : ℚ) + 1) * (sigma D' : ℚ) := by exact_mod_cast hσeq
  have hDQ : (D : ℚ) = (q : ℚ) * (D' : ℚ) := by exact_mod_cast hDeq
  have hgeQ : (2 : ℚ) * (D : ℚ) ≤ (sigma D : ℚ) := by exact_mod_cast hge
  have hleQ : (sigma D : ℚ) ≤ 2 * (D : ℚ) + (K : ℚ) := by exact_mod_cast hle
  constructor <;> linarith

/-- Product of prime-power `I`-factors is coordwise monotone in exponents. -/
theorem w18_prod_f_mono {S : Finset ℕ} (hSprime : ∀ p ∈ S, p.Prime)
    {e1 e2 : ℕ → ℕ} (hle : ∀ p ∈ S, e1 p ≤ e2 p) :
    (∏ p ∈ S, (sigma (p ^ (e1 p)) : ℚ) / (p ^ (e1 p) : ℚ)) ≤
    ∏ p ∈ S, (sigma (p ^ (e2 p)) : ℚ) / (p ^ (e2 p) : ℚ) := by
  apply Finset.prod_le_prod
  · intro p _
    positivity
  · intro p hp
    exact w17_factor_mono (hSprime p hp) (hle p hp)

/-- Analytic threshold exclusion (no grid): corner certs + size cert imply
no window tuple with `q*D' > 10^8`. -/
theorem w18_grid_excl_of_thresholds {S : Finset ℕ} {q K : ℕ} {t : ℕ → ℕ}
    (hSprime : ∀ p ∈ S, p.Prime)
    (hthr : ∀ p ∈ S, (K : ℚ) < ((q : ℚ) + 1) *
      ((∏ i ∈ S, sigma (i ^ (if i = p then t p else 1))) : ℚ) -
      2 * (q : ℚ) * ((∏ i ∈ S, i ^ (if i = p then t p else 1)) : ℚ))
    (hsize : q * (∏ i ∈ S, i ^ (t i - 1)) ≤ 100000000)
    {D' : ℕ} (hD'0 : D' ≠ 0) (hsupp : D'.primeFactors = S)
    (hE0 : (0 : ℚ) ≤ ((q : ℚ) + 1) * (sigma D' : ℚ) - 2 * (q : ℚ) * (D' : ℚ))
    (hEK : ((q : ℚ) + 1) * (sigma D' : ℚ) - 2 * (q : ℚ) * (D' : ℚ) ≤ (K : ℚ))
    (hbig : 100000000 < q * D') : False := by
  have he1 : ∀ p ∈ S, 1 ≤ D'.factorization p := by
    intro p hp
    have hp' : p ∈ D'.primeFactors := by rw [hsupp]; exact hp
    exact (hSprime p hp).factorization_pos_of_dvd hD'0
      (Nat.mem_primeFactors.mp hp').2.1
  have hD'prodQ : (D' : ℚ) = ∏ i ∈ S, (i : ℚ) ^ (D'.factorization i) :=
    w18_Mprod_of_supp hD'0 hsupp
  have hIeq : I D' = ∏ i ∈ S, (sigma (i ^ (D'.factorization i)) : ℚ) /
      (i ^ (D'.factorization i) : ℚ) := by
    rw [w508_I_eq_prod hD'0, hsupp]
  have hσeq' : (sigma D' : ℚ) = (D' : ℚ) * I D' := by
    have hD'Q : (D' : ℚ) ≠ 0 := by exact_mod_cast hD'0
    unfold I
    field_simp [hD'Q]
  by_cases hex : ∃ p ∈ S, t p ≤ D'.factorization p
  · obtain ⟨p, hpS, hpe⟩ := hex
    have hthr' := hthr p hpS
    push_cast at hthr'
    have hle_exp : ∀ i ∈ S, (if i = p then t p else 1) ≤ D'.factorization i := by
      intro i hi
      by_cases hi2 : i = p
      · subst hi2
        rw [if_pos rfl]
        exact hpe
      · rw [if_neg hi2]
        exact he1 i hi
    have hImono : (∏ i ∈ S, (sigma (i ^ (if i = p then t p else 1)) : ℚ) /
        (i ^ (if i = p then t p else 1) : ℚ)) ≤ I D' := by
      rw [hIeq]
      exact w18_prod_f_mono hSprime (e1 := fun i => if i = p then t p else 1)
        (e2 := D'.factorization) hle_exp
    have hDmono : (∏ i ∈ S, (i : ℚ) ^ (if i = p then t p else 1)) ≤ (D' : ℚ) := by
      rw [hD'prodQ]
      apply Finset.prod_le_prod
      · intro i _
        positivity
      · intro i hi
        exact pow_le_pow_right₀ (by exact_mod_cast (hSprime i hi).one_le) (hle_exp i hi)
    have hDTppos : (0 : ℚ) < ∏ i ∈ S, (i : ℚ) ^ (if i = p then t p else 1) := by
      apply Finset.prod_pos
      intro i hi
      exact pow_pos (by exact_mod_cast (hSprime i hi).pos) _
    have hSId : (∏ i ∈ S, (sigma (i ^ (if i = p then t p else 1)) : ℚ)) =
        (∏ i ∈ S, (i : ℚ) ^ (if i = p then t p else 1)) *
        ∏ i ∈ S, (sigma (i ^ (if i = p then t p else 1)) : ℚ) /
          (i ^ (if i = p then t p else 1) : ℚ) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i hi
      have hne : ((i : ℚ) ^ (if i = p then t p else 1)) ≠ 0 :=
        pow_ne_zero _ (by exact_mod_cast (hSprime i hi).pos.ne')
      field_simp [hne]
    have hETp : ((q : ℚ) + 1) * (∏ i ∈ S, (sigma (i ^ (if i = p then t p else 1)) : ℚ)) -
        2 * (q : ℚ) * (∏ i ∈ S, (i : ℚ) ^ (if i = p then t p else 1)) =
        (∏ i ∈ S, (i : ℚ) ^ (if i = p then t p else 1)) *
        (((q : ℚ) + 1) * (∏ i ∈ S, (sigma (i ^ (if i = p then t p else 1)) : ℚ) /
          (i ^ (if i = p then t p else 1) : ℚ)) - 2 * (q : ℚ)) := by
      rw [hSId]; ring
    rw [hETp] at hthr'
    have hbrpos : (0 : ℚ) < ((q : ℚ) + 1) * (∏ i ∈ S,
        (sigma (i ^ (if i = p then t p else 1)) : ℚ) /
        (i ^ (if i = p then t p else 1) : ℚ)) - 2 * (q : ℚ) := by
      by_contra hle0
      push_neg at hle0
      have hnp := mul_nonpos_of_nonneg_of_nonpos hDTppos.le hle0
      have hK0 : (0 : ℚ) ≤ (K : ℚ) := Nat.cast_nonneg K
      linarith
    have hED' : ((q : ℚ) + 1) * (sigma D' : ℚ) - 2 * (q : ℚ) * (D' : ℚ) =
        (D' : ℚ) * (((q : ℚ) + 1) * I D' - 2 * (q : ℚ)) := by
      rw [hσeq']; ring
    have hmonoE := mul_le_mul hDmono (show ((q : ℚ) + 1) * (∏ i ∈ S,
        (sigma (i ^ (if i = p then t p else 1)) : ℚ) /
        (i ^ (if i = p then t p else 1) : ℚ)) - 2 * (q : ℚ) ≤
        ((q : ℚ) + 1) * I D' - 2 * (q : ℚ) by
          have hmul := mul_le_mul_of_nonneg_left hImono
            (show (0 : ℚ) ≤ (q : ℚ) + 1 by positivity)
          linarith [hmul])
      hbrpos.le (Nat.cast_nonneg D')
    linarith [hEK, hthr', hmonoE, hED']
  · push_neg at hex
    have hD'prodN : D' = ∏ i ∈ S, i ^ (D'.factorization i) := by
      have h := Nat.prod_primeFactors_pow_factorization hD'0
      rw [hsupp] at h
      exact h
    have hleN : (∏ i ∈ S, i ^ (D'.factorization i)) ≤ ∏ i ∈ S, i ^ (t i - 1) := by
      apply Finset.prod_le_prod
      · intro i _
        exact Nat.zero_le _
      · intro i hi
        apply pow_le_pow_right₀ (hSprime i hi).one_le
        have hlt := hex i hi
        omega
    have hqle : q * D' ≤ q * (∏ i ∈ S, i ^ (t i - 1)) := by
      rw [hD'prodN]
      exact Nat.mul_le_mul_left q hleN
    omega

/-- Second-order pair bound (upper): `∏(1-u) ≤ 1 - Σu + (Σu)²/2`. -/
theorem w18_prod_one_sub_le {S : Finset ℕ} {u : ℕ → ℚ}
    (hu0 : ∀ i ∈ S, 0 ≤ u i) (hu1 : ∀ i ∈ S, u i ≤ 1) :
    (∏ i ∈ S, (1 - u i)) ≤ 1 - (∑ i ∈ S, u i) + (∑ i ∈ S, u i) ^ 2 / 2 := by
  revert hu0 hu1
  induction S using Finset.induction with
  | empty => intro _ _; simp
  | insert a S ha ih =>
    intro hu0 hu1
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hu0a := hu0 a (Finset.mem_insert_self a S)
    have hu1a := hu1 a (Finset.mem_insert_self a S)
    have ih' := ih (fun i hi => hu0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hu1 i (Finset.mem_insert_of_mem hi))
    have h1 : (1 - u a) * (∏ i ∈ S, (1 - u i)) ≤
        (1 - u a) * (1 - (∑ i ∈ S, u i) + (∑ i ∈ S, u i) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left ih' (by linarith)
    have hnn : 0 ≤ u a * (∑ i ∈ S, u i) ^ 2 / 2 := by
      have h := mul_nonneg hu0a (sq_nonneg (∑ i ∈ S, u i))
      linarith
    have hnn2 : 0 ≤ (u a) ^ 2 / 2 := by
      have h := sq_nonneg (u a)
      linarith
    have h2 : (1 - u a) * (1 - (∑ i ∈ S, u i) + (∑ i ∈ S, u i) ^ 2 / 2) ≤
        1 - (u a + (∑ i ∈ S, u i)) + (u a + (∑ i ∈ S, u i)) ^ 2 / 2 := by
      nlinarith [hnn, hnn2]
    linarith [h1, h2]

/-- First-order lower bound: `1 - Σu ≤ ∏(1-u)`. -/
theorem w18_one_sub_prod_le {S : Finset ℕ} {u : ℕ → ℚ}
    (hu0 : ∀ i ∈ S, 0 ≤ u i) (hu1 : ∀ i ∈ S, u i ≤ 1) :
    1 - (∑ i ∈ S, u i) ≤ ∏ i ∈ S, (1 - u i) := by
  revert hu0 hu1
  induction S using Finset.induction with
  | empty => intro _ _; simp
  | insert a S ha ih =>
    intro hu0 hu1
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hu0a := hu0 a (Finset.mem_insert_self a S)
    have hu1a := hu1 a (Finset.mem_insert_self a S)
    have hS0 : ∀ i ∈ S, 0 ≤ u i := fun i hi => hu0 i (Finset.mem_insert_of_mem hi)
    have ih' := ih hS0 (fun i hi => hu1 i (Finset.mem_insert_of_mem hi))
    have h1 : (1 - u a) * (1 - (∑ i ∈ S, u i)) ≤ (1 - u a) * (∏ i ∈ S, (1 - u i)) :=
      mul_le_mul_of_nonneg_left ih' (by linarith)
    have hnn : 0 ≤ u a * (∑ i ∈ S, u i) :=
      mul_nonneg hu0a (Finset.sum_nonneg hS0)
    nlinarith [h1, hnn]

/-- Window implies second-order pinning of `Σ_p p^{-(e_p+1)}` (δ in md). -/
theorem w18_window_sum_bounds {S : Finset ℕ} {q K D' : ℕ}
    (hSprime : ∀ p ∈ S, p.Prime) (hD'0 : D' ≠ 0) (hsupp : D'.primeFactors = S)
    (hE0 : (0 : ℚ) ≤ ((q : ℚ) + 1) * (sigma D' : ℚ) - 2 * (q : ℚ) * (D' : ℚ))
    (hEK : ((q : ℚ) + 1) * (sigma D' : ℚ) - 2 * (q : ℚ) * (D' : ℚ) ≤ (K : ℚ)) :
    (2 * (q : ℚ) / ((q : ℚ) + 1)) ≤
      (∏ p ∈ S, (p : ℚ) / ((p : ℚ) - 1)) *
      (1 - (∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ (D'.factorization p + 1)) +
        (∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ (D'.factorization p + 1)) ^ 2 / 2) ∧
    (∏ p ∈ S, (p : ℚ) / ((p : ℚ) - 1)) *
      (1 - (∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ (D'.factorization p + 1))) *
      ((q : ℚ) + 1) ≤ 2 * (q : ℚ) + (K : ℚ) / (D' : ℚ) := by
  have hσeq' : (sigma D' : ℚ) = (D' : ℚ) * I D' := by
    have hD'Q : (D' : ℚ) ≠ 0 := by exact_mod_cast hD'0
    unfold I
    field_simp [hD'Q]
  have hD'pos : (0 : ℚ) < (D' : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hD'0
  have hq1pos : (0 : ℚ) < (q : ℚ) + 1 := by positivity
  have hIform : I D' = (∏ p ∈ S, (p : ℚ) / ((p : ℚ) - 1)) *
      ∏ p ∈ S, (1 - (1 : ℚ) / (p : ℚ) ^ (D'.factorization p + 1)) := by
    have h := w18_I_formula hD'0
    rw [hsupp] at h
    rw [h]
    congr 1
  have hSinfpos : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) / ((p : ℚ) - 1) := by
    apply Finset.prod_pos
    intro p hp
    have hp' := hSprime p hp
    apply div_pos (by exact_mod_cast hp'.pos)
    have h1p : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp'.one_lt
    linarith
  have hu0 : ∀ p ∈ S, 0 ≤ (1 : ℚ) / (p : ℚ) ^ (D'.factorization p + 1) := by
    intro p _
    positivity
  have hu1 : ∀ p ∈ S, (1 : ℚ) / (p : ℚ) ^ (D'.factorization p + 1) ≤ 1 := by
    intro p hp
    have hp' := hSprime p hp
    have h1p : (1 : ℚ) ≤ (p : ℚ) ^ (D'.factorization p + 1) := by
      exact_mod_cast Nat.one_le_pow _ _ hp'.pos
    rw [div_le_one (pow_pos (by exact_mod_cast hp'.pos) _)]
    exact h1p
  have hpair := w18_prod_one_sub_le hu0 hu1
  have hlow := w18_one_sub_prod_le hu0 hu1
  have hIlo : 2 * (q : ℚ) / ((q : ℚ) + 1) ≤ I D' := by
    rw [div_le_iff₀ hq1pos]
    have h1 : (0 : ℚ) ≤ (D' : ℚ) * (I D' * ((q : ℚ) + 1)) - (D' : ℚ) * (2 * (q : ℚ)) := by
      rw [hσeq'] at hE0
      linarith [hE0]
    have h2 := le_of_mul_le_mul_left (show (D' : ℚ) * (2 * (q : ℚ)) ≤
        (D' : ℚ) * (I D' * ((q : ℚ) + 1)) by linarith [h1]) hD'pos
    linarith [h2]
  have hIhi2 : I D' * ((q : ℚ) + 1) ≤ 2 * (q : ℚ) + (K : ℚ) / (D' : ℚ) := by
    have hD'Q : (D' : ℚ) ≠ 0 := ne_of_gt hD'pos
    have hKD : (D' : ℚ) * ((K : ℚ) / (D' : ℚ)) = (K : ℚ) := by field_simp [hD'Q]
    have h1 : (D' : ℚ) * (I D' * ((q : ℚ) + 1)) ≤
        (D' : ℚ) * (2 * (q : ℚ) + (K : ℚ) / (D' : ℚ)) := by
      rw [mul_add (D' : ℚ) (2 * (q : ℚ)) ((K : ℚ) / (D' : ℚ)), hKD]
      have hEK2 := hEK
      rw [hσeq'] at hEK2
      linarith [hEK2]
    exact le_of_mul_le_mul_left h1 hD'pos
  constructor
  · have hle : I D' ≤ (∏ p ∈ S, (p : ℚ) / ((p : ℚ) - 1)) *
        (1 - (∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ (D'.factorization p + 1)) +
          (∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ (D'.factorization p + 1)) ^ 2 / 2) := by
      rw [hIform]
      exact mul_le_mul_of_nonneg_left hpair hSinfpos.le
    linarith [hIlo, hle]
  · have hle2 : (∏ p ∈ S, (p : ℚ) / ((p : ℚ) - 1)) *
        (1 - (∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ (D'.factorization p + 1))) ≤ I D' := by
      rw [hIform]
      exact mul_le_mul_of_nonneg_left hlow hSinfpos.le
    have hmul := mul_le_mul_of_nonneg_right hle2 hq1pos.le
    linarith [hmul, hIhi2]


theorem w18_excl_A_3_7_11_q5 {D D' : ℕ} (hDeq : D = 5 * D')
    (hsupp : D'.primeFactors = ({3,7,11} : Finset ℕ)) (hD'0 : D' ≠ 0)
    (hge : 2 * D ≤ sigma D) (hle : sigma D ≤ 2 * D + 52)
    (hbig : 100000000 < D) : False := by
  have hqnD' : ¬ (5 : ℕ) ∣ D' := by
    intro h
    have hmem : (5 : ℕ) ∈ D'.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by norm_num, h, hD'0⟩
    rw [hsupp] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h1 | h1 <;> omega
  have hcop : Nat.Coprime 5 D' :=
    (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hqnD'
  have hσeq : sigma D = (5 + 1) * sigma D' := by
    rw [hDeq, sigma_mul_of_coprime hcop, sigma_prime 5 (by norm_num)]
  obtain ⟨hE0, hEK⟩ := w18_E_of_window hDeq hσeq hge hle
  have hbig' : 100000000 < 5 * D' := by rw [← hDeq]; exact hbig
  refine w18_grid_excl_of_thresholds (S := ({3,7,11} : Finset ℕ)) (q := 5) (K := 52)
    (t := fun _ => 2) ?_ ?_ ?_ hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hEK) hbig'
  · intro p hp
    fin_cases hp <;> norm_num
  · intro p hp
    fin_cases hp
    · -- p = 3 corner
      have hif3 : (if (3 : ℕ) = 3 then (2 : ℕ) else 1) = 2 := by decide
      have hif7 : (if (7 : ℕ) = 3 then (2 : ℕ) else 1) = 1 := by decide
      have hif11 : (if (11 : ℕ) = 3 then (2 : ℕ) else 1) = 1 := by decide
      push_cast
      simp only [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11} : Finset ℕ) by decide), Finset.prod_singleton, hif3, hif7, hif11, sigma_prime_pow_sum (show Nat.Prime 3 by norm_num), sigma_prime_pow_sum (show Nat.Prime 7 by norm_num), sigma_prime_pow_sum (show Nat.Prime 11 by norm_num), Finset.sum_range_succ]
      norm_num
    · -- p = 7 corner
      have hif3 : (if (3 : ℕ) = 7 then (2 : ℕ) else 1) = 1 := by decide
      have hif7 : (if (7 : ℕ) = 7 then (2 : ℕ) else 1) = 2 := by decide
      have hif11 : (if (11 : ℕ) = 7 then (2 : ℕ) else 1) = 1 := by decide
      push_cast
      simp only [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11} : Finset ℕ) by decide), Finset.prod_singleton, hif3, hif7, hif11, sigma_prime_pow_sum (show Nat.Prime 3 by norm_num), sigma_prime_pow_sum (show Nat.Prime 7 by norm_num), sigma_prime_pow_sum (show Nat.Prime 11 by norm_num), Finset.sum_range_succ]
      norm_num
    · -- p = 11 corner
      have hif3 : (if (3 : ℕ) = 11 then (2 : ℕ) else 1) = 1 := by decide
      have hif7 : (if (7 : ℕ) = 11 then (2 : ℕ) else 1) = 1 := by decide
      have hif11 : (if (11 : ℕ) = 11 then (2 : ℕ) else 1) = 2 := by decide
      push_cast
      simp only [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11} : Finset ℕ) by decide), Finset.prod_singleton, hif3, hif7, hif11, sigma_prime_pow_sum (show Nat.Prime 3 by norm_num), sigma_prime_pow_sum (show Nat.Prime 7 by norm_num), sigma_prime_pow_sum (show Nat.Prime 11 by norm_num), Finset.sum_range_succ]
      norm_num
  · norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11} : Finset ℕ) by decide), Finset.prod_singleton]

theorem w18_excl_A_full_q19 {D D' : ℕ} (hDeq : D = 19 * D')
    (hsupp : D'.primeFactors = ({3,7,11,13,17} : Finset ℕ)) (hD'0 : D' ≠ 0)
    (hge : 2 * D ≤ sigma D) (hle : sigma D ≤ 2 * D + 52)
    (hbig : 100000000 < D) : False := by
  have hqnD' : ¬ (19 : ℕ) ∣ D' := by
    intro h
    have hmem : (19 : ℕ) ∈ D'.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by norm_num, h, hD'0⟩
    rw [hsupp] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h1 | h1 | h1 | h1 <;> omega
  have hcop : Nat.Coprime 19 D' :=
    (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hqnD'
  have hσeq : sigma D = (19 + 1) * sigma D' := by
    rw [hDeq, sigma_mul_of_coprime hcop, sigma_prime 19 (by norm_num)]
  obtain ⟨hE0, hEK⟩ := w18_E_of_window hDeq hσeq hge hle
  have hbig' : 100000000 < 19 * D' := by rw [← hDeq]; exact hbig
  refine w18_grid_excl_of_thresholds (S := ({3,7,11,13,17} : Finset ℕ)) (q := 19) (K := 52)
    (t := fun _ => 2) ?_ ?_ ?_ hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hEK) hbig'
  · intro p hp
    fin_cases hp <;> norm_num
  · intro p hp
    fin_cases hp
    · -- p = 3 corner
      have hif3 : (if (3 : ℕ) = 3 then (2 : ℕ) else 1) = 2 := by decide
      have hif7 : (if (7 : ℕ) = 3 then (2 : ℕ) else 1) = 1 := by decide
      have hif11 : (if (11 : ℕ) = 3 then (2 : ℕ) else 1) = 1 := by decide
      have hif13 : (if (13 : ℕ) = 3 then (2 : ℕ) else 1) = 1 := by decide
      have hif17 : (if (17 : ℕ) = 3 then (2 : ℕ) else 1) = 1 := by decide
      push_cast
      simp only [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton, hif3, hif7, hif11, hif13, hif17, sigma_prime_pow_sum (show Nat.Prime 3 by norm_num), sigma_prime_pow_sum (show Nat.Prime 7 by norm_num), sigma_prime_pow_sum (show Nat.Prime 11 by norm_num), sigma_prime_pow_sum (show Nat.Prime 13 by norm_num), sigma_prime_pow_sum (show Nat.Prime 17 by norm_num), Finset.sum_range_succ]
      norm_num
    · -- p = 7 corner
      have hif3 : (if (3 : ℕ) = 7 then (2 : ℕ) else 1) = 1 := by decide
      have hif7 : (if (7 : ℕ) = 7 then (2 : ℕ) else 1) = 2 := by decide
      have hif11 : (if (11 : ℕ) = 7 then (2 : ℕ) else 1) = 1 := by decide
      have hif13 : (if (13 : ℕ) = 7 then (2 : ℕ) else 1) = 1 := by decide
      have hif17 : (if (17 : ℕ) = 7 then (2 : ℕ) else 1) = 1 := by decide
      push_cast
      simp only [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton, hif3, hif7, hif11, hif13, hif17, sigma_prime_pow_sum (show Nat.Prime 3 by norm_num), sigma_prime_pow_sum (show Nat.Prime 7 by norm_num), sigma_prime_pow_sum (show Nat.Prime 11 by norm_num), sigma_prime_pow_sum (show Nat.Prime 13 by norm_num), sigma_prime_pow_sum (show Nat.Prime 17 by norm_num), Finset.sum_range_succ]
      norm_num
    · -- p = 11 corner
      have hif3 : (if (3 : ℕ) = 11 then (2 : ℕ) else 1) = 1 := by decide
      have hif7 : (if (7 : ℕ) = 11 then (2 : ℕ) else 1) = 1 := by decide
      have hif11 : (if (11 : ℕ) = 11 then (2 : ℕ) else 1) = 2 := by decide
      have hif13 : (if (13 : ℕ) = 11 then (2 : ℕ) else 1) = 1 := by decide
      have hif17 : (if (17 : ℕ) = 11 then (2 : ℕ) else 1) = 1 := by decide
      push_cast
      simp only [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton, hif3, hif7, hif11, hif13, hif17, sigma_prime_pow_sum (show Nat.Prime 3 by norm_num), sigma_prime_pow_sum (show Nat.Prime 7 by norm_num), sigma_prime_pow_sum (show Nat.Prime 11 by norm_num), sigma_prime_pow_sum (show Nat.Prime 13 by norm_num), sigma_prime_pow_sum (show Nat.Prime 17 by norm_num), Finset.sum_range_succ]
      norm_num
    · -- p = 13 corner
      have hif3 : (if (3 : ℕ) = 13 then (2 : ℕ) else 1) = 1 := by decide
      have hif7 : (if (7 : ℕ) = 13 then (2 : ℕ) else 1) = 1 := by decide
      have hif11 : (if (11 : ℕ) = 13 then (2 : ℕ) else 1) = 1 := by decide
      have hif13 : (if (13 : ℕ) = 13 then (2 : ℕ) else 1) = 2 := by decide
      have hif17 : (if (17 : ℕ) = 13 then (2 : ℕ) else 1) = 1 := by decide
      push_cast
      simp only [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton, hif3, hif7, hif11, hif13, hif17, sigma_prime_pow_sum (show Nat.Prime 3 by norm_num), sigma_prime_pow_sum (show Nat.Prime 7 by norm_num), sigma_prime_pow_sum (show Nat.Prime 11 by norm_num), sigma_prime_pow_sum (show Nat.Prime 13 by norm_num), sigma_prime_pow_sum (show Nat.Prime 17 by norm_num), Finset.sum_range_succ]
      norm_num
    · -- p = 17 corner
      have hif3 : (if (3 : ℕ) = 17 then (2 : ℕ) else 1) = 1 := by decide
      have hif7 : (if (7 : ℕ) = 17 then (2 : ℕ) else 1) = 1 := by decide
      have hif11 : (if (11 : ℕ) = 17 then (2 : ℕ) else 1) = 1 := by decide
      have hif13 : (if (13 : ℕ) = 17 then (2 : ℕ) else 1) = 1 := by decide
      have hif17 : (if (17 : ℕ) = 17 then (2 : ℕ) else 1) = 2 := by decide
      push_cast
      simp only [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton, hif3, hif7, hif11, hif13, hif17, sigma_prime_pow_sum (show Nat.Prime 3 by norm_num), sigma_prime_pow_sum (show Nat.Prime 7 by norm_num), sigma_prime_pow_sum (show Nat.Prime 11 by norm_num), sigma_prime_pow_sum (show Nat.Prime 13 by norm_num), sigma_prime_pow_sum (show Nat.Prime 17 by norm_num), Finset.sum_range_succ]
      norm_num
  · norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({7,11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (7 : ℕ) ∉ ({11,13,17} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({13,17} : Finset ℕ) by decide), Finset.prod_insert (show (13 : ℕ) ∉ ({17} : Finset ℕ) by decide), Finset.prod_singleton]

/-- Assembly: f1–f8 chunk theorems chained over `q ∈ w12QsA/B`, modulo exactly
the two grid residuals (21 combos remaining after the two exclusions above). -/
theorem w17DeltaWindowQ_of_grid (hgrA : w19GridResidualA)
    (hgrB : w19GridResidualB_f7) : w17DeltaWindowQ := by
  constructor
  · intro M q hadm hpmax hβ D hD hgt hres hge hle hqD
    have hqmem : q ∈ w12QsA := w20_q_mem_betaA hadm hpmax hβ
    have hcases : q = 5 ∨ q = 19 ∨ q = 23 ∨ q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 41 ∨
        q = 43 ∨ q = 47 ∨ q = 53 ∨ q = 59 ∨ q = 61 := by
      simpa [w12QsA] using hqmem
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact w18_windowQ_betaA_q5 hgrA M 5 hadm hpmax hβ (by decide) D hD hgt hres hge hle hqD
    · exact w18_windowQ_betaA_q19_23 hgrA M 19 hadm hpmax hβ (by decide) D hD hgt hres hge hle hqD
    · exact w18_windowQ_betaA_q19_23 hgrA M 23 hadm hpmax hβ (by decide) D hD hgt hres hge hle hqD
    · exact w18_windowQ_betaA_q29_31 hgrA M 29 hadm hpmax hβ (by decide) D hD hgt hres hge hle hqD
    · exact w18_windowQ_betaA_q29_31 hgrA M 31 hadm hpmax hβ (by decide) D hD hgt hres hge hle hqD
    · exact w18_windowQ_betaA_q37_41 hgrA M 37 hadm hpmax hβ (by decide) D hD hgt hres hge hle hqD
    · exact w18_windowQ_betaA_q37_41 hgrA M 41 hadm hpmax hβ (by decide) D hD hgt hres hge hle hqD
    · exact w18_windowQ_betaA_q43_47 hgrA M 43 hadm hpmax hβ (by decide) D hD hgt hres hge hle hqD
    · exact w18_windowQ_betaA_q43_47 hgrA M 47 hadm hpmax hβ (by decide) D hD hgt hres hge hle hqD
    · exact w18_windowQ_betaA_q53_61 hgrA M 53 hadm hpmax hβ (by decide) D hD hgt hres hge hle hqD
    · exact w18_windowQ_betaA_q53_61 hgrA M 59 hadm hpmax hβ (by decide) D hD hgt hres hge hle hqD
    · exact w18_windowQ_betaA_q53_61 hgrA M 61 hadm hpmax hβ (by decide) D hD hgt hres hge hle hqD
  · intro M q hadm hpmax hβ D hD hgt hres hge hle hqD
    have hqmem : q ∈ w12QsB := w20_q_mem_betaB hadm hpmax hβ
    have hcases : q = 5 ∨ q = 7 ∨ q = 13 ∨ q = 29 := by
      simpa [w12QsB] using hqmem
    rcases hcases with rfl | rfl | rfl | rfl
    · exact w18_windowQ_betaB_5_7 hgrB M 5 hadm hpmax hβ (by decide) D hD hgt hres hge hle hqD
    · exact w18_windowQ_betaB_5_7 hgrB M 7 hadm hpmax hβ (by decide) D hD hgt hres hge hle hqD
    · exact w18_windowQ_betaB_13_29 hgrB M 13 hadm hpmax hβ (by decide) D hD hgt hres hge hle hqD
    · exact w18_windowQ_betaB_13_29 hgrB M 29 hadm hpmax hβ (by decide) D hD hgt hres hge hle hqD

/-- `D ≤ 10^8` window part (βa), modulo `w16MidCheckerA`: exact split. -/
theorem w18_window_slack_le_of_midCheckerA (hcheck : w16MidCheckerA) {M q D : ℕ}
    (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M) (hβ : w8BetaA M)
    (hDprop : D ∈ (M * q).properDivisors) (h276 : 276 < D) (h1e8 : D ≤ 100000000)
    (hres : w8ResidualCase D) (hge : 2 * D ≤ sigma D) (hle : sigma D ≤ 2 * D + 52)
    (hqD : q ∣ D) : (77 : ℤ) ≤ slack (M * q) D :=
  w16_mid_slack77_of_checker hcheck hadm hpmax hβ hDprop (by omega) h276 h1e8 hres

/-- `D ≤ 10^8` window part (βb), modulo `w16MidCheckerB`: exact split. -/
theorem w18_window_slack_le_of_midCheckerB (hcheck : w16MidCheckerB) {M q D : ℕ}
    (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M) (hβ : w8BetaB M)
    (hDprop : D ∈ (M * q).properDivisors) (h276 : 276 < D) (h1e8 : D ≤ 100000000)
    (hres : w8ResidualCase D) (hge : 2 * D ≤ sigma D) (hle : sigma D ≤ 2 * D + 50)
    (hqD : q ∣ D) : (75 : ℤ) ≤ slack (M * q) D :=
  w16_mid_slack75_of_checker hcheck hadm hpmax hβ hDprop (by omega) h276 h1e8 hres

/-- Exact split of claim D: `D > 10^8` modulo grid residuals (assembly),
`276 < D ≤ 10^8` modulo MidCheckers. `D ≤ 276` is outside both. -/
theorem w17_windowQ_exact_split (hgrA : w19GridResidualA)
    (hgrB : w19GridResidualB_f7) (hcheckA : w16MidCheckerA)
    (hcheckB : w16MidCheckerB) :
    w17DeltaWindowQ ∧
    (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaA M →
      ∀ D ∈ (M * q).properDivisors, 276 < D → D ≤ 100000000 → w8ResidualCase D →
        2 * D ≤ sigma D → sigma D ≤ 2 * D + 52 → q ∣ D → (77 : ℤ) ≤ slack (M * q) D) ∧
    (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaB M →
      ∀ D ∈ (M * q).properDivisors, 276 < D → D ≤ 100000000 → w8ResidualCase D →
        2 * D ≤ sigma D → sigma D ≤ 2 * D + 50 → q ∣ D → (75 : ℤ) ≤ slack (M * q) D) :=
  ⟨w17DeltaWindowQ_of_grid hgrA hgrB,
    fun M q hadm hpmax hβ D hD h276 h1e8 hres hge hle hqD =>
      w18_window_slack_le_of_midCheckerA hcheckA hadm hpmax hβ hD h276 h1e8 hres hge hle hqD,
    fun M q hadm hpmax hβ D hD h276 h1e8 hres hge hle hqD =>
      w18_window_slack_le_of_midCheckerB hcheckB hadm hpmax hβ hD h276 h1e8 hres hge hle hqD⟩

end Erdos470
