
import Erdos470.StepCost53c
import Erdos470.FitExcAlt
import Erdos470.Lifting
import Mathlib.Tactic

/-!
# Wave-18 (H2 Phase 5A): `w17DeltaWindowQ` via generated γ⁺ lemmas (chunk file)

Window `q∣D`: `E(D'q) = (q+1)σ(D') − 2qD' ∈ [0,52]`, `D'q > 10^8`, `D' ∣ M_β`.
Face-gap recursion γ⁺ (exact Fractions, `wave18_01_window.py`) gives caps;
kernel grid decides the rest. `E≤52` fiber cap is `w18_cap_gen` (transform of
integrated `w15_cap` at bound 26, with non-strict `E≥0` patched for `E=0`).
-/

namespace Erdos470

open Finset

set_option maxRecDepth 8192

theorem w18_I_formula {D' : ℕ} (hD'0 : D' ≠ 0) :
    I D' = (∏ p ∈ D'.primeFactors, (p : ℚ) / ((p : ℚ) - 1)) *
      w15Pi D'.primeFactors D'.factorization := by
  rw [w508_I_eq_prod hD'0]; unfold w15Pi; rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  rw [w15_sigma_pow_div (Nat.prime_of_mem_primeFactors hp)]

theorem w18_Mprod_of_supp {D' : ℕ} (hD'0 : D' ≠ 0) {Sall : Finset ℕ}
    (hsupp : D'.primeFactors = Sall) :
    (D' : ℚ) = ∏ i ∈ Sall, (i : ℚ) ^ (D'.factorization i) := by
  have h := Nat.prod_primeFactors_pow_factorization hD'0
  rw [hsupp] at h
  exact_mod_cast h

/-- Vacuous case: sentinel product `≤ 2q/(q+1)` forces `E(D'q) < 0`. -/
theorem w18_window_false_of_thr {D' q : ℕ} (hq : q.Prime) (hD'0 : D' ≠ 0)
    (hthr : (∏ p ∈ D'.primeFactors, (p : ℚ) / ((p : ℚ) - 1)) ≤
      2 * (q : ℚ) / ((q : ℚ) + 1))
    (hE0 : 0 ≤ ((q : ℚ) + 1) * (sigma D' : ℚ) - 2 * (q : ℚ) * (D' : ℚ)) : False := by
  have hI := w18_I_formula hD'0
  have hIinf_pos : (0 : ℚ) < ∏ p ∈ D'.primeFactors, (p : ℚ) / ((p : ℚ) - 1) := by
    apply Finset.prod_pos
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    apply div_pos (by exact_mod_cast hp'.pos)
    have h1p : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp'.one_lt
    linarith
  have hEpos : (2 * (q : ℚ)) / ((q : ℚ) + 1) ≤ I D' := by
    unfold I
    rw [div_le_div_iff₀ (show (0 : ℚ) < (q : ℚ) + 1 by positivity)
      (show (0 : ℚ) < (D' : ℚ) by exact_mod_cast Nat.pos_of_ne_zero hD'0)]
    linarith [hE0]
  rw [hI] at hEpos
  have hPiGe1 : (1 : ℚ) ≤ w15Pi D'.primeFactors D'.factorization := by
    by_contra hlt
    push Not at hlt
    have hlt' : (∏ p ∈ D'.primeFactors, (p : ℚ) / ((p : ℚ) - 1)) *
        w15Pi D'.primeFactors D'.factorization <
        (∏ p ∈ D'.primeFactors, (p : ℚ) / ((p : ℚ) - 1)) := by
      calc (∏ p ∈ D'.primeFactors, (p : ℚ) / ((p : ℚ) - 1)) *
            w15Pi D'.primeFactors D'.factorization
          < (∏ p ∈ D'.primeFactors, (p : ℚ) / ((p : ℚ) - 1)) * 1 :=
            mul_lt_mul_of_pos_left hlt hIinf_pos
        _ = (∏ p ∈ D'.primeFactors, (p : ℚ) / ((p : ℚ) - 1)) := mul_one _
    linarith [hEpos, hthr, hlt']
  have hPiLe1 : w15Pi D'.primeFactors D'.factorization ≤ 1 :=
    w15Pi_le_one (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have hPiEq : w15Pi D'.primeFactors D'.factorization = 1 := le_antisymm hPiLe1 hPiGe1
  by_cases hD1 : D' = 1
  · subst hD1
    simp only [sigma_one] at hE0
    push_cast at hE0
    have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq.two_le
    linarith [hE0, hq2]
  · obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hD1
    have hpD' : p ∈ D'.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩
    have hsplit := w15Pi_erase (S := D'.primeFactors) (e := D'.factorization) hpD'
    have hle1 : w15Pi (D'.primeFactors.erase p) D'.factorization ≤ 1 :=
      w15Pi_le_one (fun i hi => (Nat.prime_of_mem_primeFactors
        (Finset.mem_of_mem_erase hi)).two_le)
    have hapos : (0 : ℚ) < 1 / (p : ℚ) ^ (D'.factorization p + 1) :=
      w15_a_pos hp.two_le _
    have hnn : (0 : ℚ) ≤ 1 - 1 / (p : ℚ) ^ (D'.factorization p + 1) := by
      have h := w15_a_le_one hp.two_le (D'.factorization p)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hle1 hnn
    have hle2 : (1 - 1 / (p : ℚ) ^ (D'.factorization p + 1)) *
        w15Pi (D'.primeFactors.erase p) D'.factorization ≤
        1 - 1 / (p : ℚ) ^ (D'.factorization p + 1) := by
      simpa using hmul
    rw [hsplit] at hPiEq
    linarith [hle2, hPiEq, hapos]

theorem w18_cap_gen {M q p K0 : ℕ} {Sall Svar : Finset ℕ} {Iinf δ γ : ℚ} {vmin : ℕ → ℕ}
    (hq : q.Prime) (hqn : ¬ (q ∣ M)) (hMne : M ≠ 0)
    (hI : I M = Iinf * w15Pi Svar M.factorization)
    (hMprod : (M : ℚ) = ∏ i ∈ Sall, (i : ℚ) ^ (M.factorization i))
    (hsub : Svar ⊆ Sall) (hpVar : p ∈ Svar) (hpAll : p ∈ Sall)
    (hIinf : 0 < Iinf)
    (hδ : δ = 1 - (2 * (q : ℚ)) / (((q : ℚ) + 1) * Iinf))
    (hvmin : ∀ i ∈ Sall, vmin i ≤ M.factorization i)
    (h2le : ∀ i ∈ Sall, 2 ≤ i)
    (hgap : ∀ e : ℕ → ℕ, (∀ i ∈ Svar.erase p, vmin i ≤ e i) →
      w15Pi (Svar.erase p) e ≤ 1 - δ ∨ 1 - δ + γ ≤ w15Pi (Svar.erase p) e)
    (hγ : 0 < γ)
    (hEpos : (2 * (q : ℚ)) / ((q : ℚ) + 1) ≤ I M)
    (hE26 : ((q : ℚ) + 1) * (sigma M : ℚ) - 2 * (q : ℚ) * (M : ℚ) ≤ (K0 : ℚ)) :
    (p : ℚ) ^ (M.factorization p) ≤
      ((K0 : ℚ) / (∏ i ∈ Sall.erase p, (i : ℚ) ^ (vmin i)) + ((q : ℚ) + 1) * Iinf / (p : ℚ)) /
        (((q : ℚ) + 1) * Iinf * γ) := by
  have hq1 : (0 : ℚ) < (q : ℚ) + 1 := by positivity
  have hp2 : 2 ≤ p := h2le p hpAll
  have hp0 : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (show 0 < p by omega)
  have hPiAllGe : 1 - δ ≤ w15Pi Svar M.factorization := by
    have hthr : 1 - δ = (2 * (q : ℚ)) / (((q : ℚ) + 1) * Iinf) := by rw [hδ]; ring
    rw [hthr, div_le_iff₀ (mul_pos hq1 hIinf)]
    rw [hI] at hEpos
    have h2 := (div_le_iff₀ hq1).mp hEpos
    calc (2 : ℚ) * (q : ℚ) ≤ (Iinf * w15Pi Svar M.factorization) * ((q : ℚ) + 1) := h2
      _ = w15Pi Svar M.factorization * (((q : ℚ) + 1) * Iinf) := by ring
  have hsplit := w15Pi_erase (S := Svar) (e := M.factorization) hpVar
  have herase2 : ∀ i ∈ Svar.erase p, 2 ≤ i :=
    fun i hi => h2le i (hsub (Finset.mem_of_mem_erase hi))
  have hPiE_le1 := w15Pi_le_one (e := M.factorization) herase2
  have hPiE_nonneg := w15Pi_nonneg (e := M.factorization) herase2
  have ha_pos : (0 : ℚ) < 1 / (p : ℚ) ^ (M.factorization p + 1) := w15_a_pos hp2 _
  have ha_le1 : (1 : ℚ) / (p : ℚ) ^ (M.factorization p + 1) ≤ 1 := w15_a_le_one hp2 _
  have hPiE_gt : 1 - δ ≤ w15Pi (Svar.erase p) M.factorization := by
    have hmul : (1 - 1 / (p : ℚ) ^ (M.factorization p + 1)) *
        w15Pi (Svar.erase p) M.factorization ≤
        w15Pi (Svar.erase p) M.factorization := by
      have hnn : (0 : ℚ) ≤ 1 / (p : ℚ) ^ (M.factorization p + 1) := by positivity
      have h := mul_le_mul_of_nonneg_right
        (show (1 : ℚ) - 1 / (p : ℚ) ^ (M.factorization p + 1) ≤ 1 by linarith) hPiE_nonneg
      simpa using h
    linarith [hsplit ▸ hPiAllGe]
  have hgapE := hgap M.factorization (fun i hi => hvmin i (hsub (Finset.mem_of_mem_erase hi)))
  have hPiE_ge : 1 - δ + γ ≤ w15Pi (Svar.erase p) M.factorization := by
    rcases hgapE with h | h
    · exfalso
      have hthrpos : (0 : ℚ) < 1 - δ := by
        have h1 : (1 : ℚ) - δ = (2 * (q : ℚ)) / (((q : ℚ) + 1) * Iinf) := by
          rw [hδ]; ring
        rw [h1]
        exact div_pos (mul_pos (by norm_num) (by exact_mod_cast hq.pos)) (mul_pos hq1 hIinf)
      have hle1a : (1 - 1 / (p : ℚ) ^ (M.factorization p + 1)) *
          w15Pi (Svar.erase p) M.factorization ≤
          w15Pi (Svar.erase p) M.factorization := by
        have hnn : (0 : ℚ) ≤ 1 / (p : ℚ) ^ (M.factorization p + 1) := by positivity
        have hmul := mul_le_mul_of_nonneg_right
          (show (1 : ℚ) - 1 / (p : ℚ) ^ (M.factorization p + 1) ≤ 1 by linarith) hPiE_nonneg
        simpa using hmul
      have heq1 : (1 : ℚ) - δ ≤ (1 - 1 / (p : ℚ) ^ (M.factorization p + 1)) *
          w15Pi (Svar.erase p) M.factorization := by
        rw [← hsplit]
        exact hPiAllGe
      have heq2 : w15Pi (Svar.erase p) M.factorization = 1 - δ := by
        linarith [h, heq1, hle1a]
      have heq3 : (1 / (p : ℚ) ^ (M.factorization p + 1)) *
          w15Pi (Svar.erase p) M.factorization = 0 := by
        have hexp : (1 - 1 / (p : ℚ) ^ (M.factorization p + 1)) *
            w15Pi (Svar.erase p) M.factorization =
            w15Pi (Svar.erase p) M.factorization -
              (1 / (p : ℚ) ^ (M.factorization p + 1)) *
                w15Pi (Svar.erase p) M.factorization := by ring
        linarith [hexp, heq1, heq2, hle1a]
      have hPi0 : w15Pi (Svar.erase p) M.factorization = 0 := by
        rcases mul_eq_zero.mp heq3 with h0 | h0
        · linarith [ha_pos, h0]
        · exact h0
      linarith [hPi0, heq2, hthrpos]
    · exact h
  have hKpos : (0 : ℚ) < ((q : ℚ) + 1) * Iinf := mul_pos hq1 hIinf
  have hKne : ((q : ℚ) + 1) * Iinf ≠ 0 := ne_of_gt hKpos
  have hthr_eq : ((q : ℚ) + 1) * Iinf * (1 - δ) = 2 * (q : ℚ) := by
    rw [hδ]
    have h1 : (1 : ℚ) - (1 - (2 * (q : ℚ)) / (((q : ℚ) + 1) * Iinf)) =
        (2 * (q : ℚ)) / (((q : ℚ) + 1) * Iinf) := by ring
    rw [h1, mul_comm (((q : ℚ) + 1) * Iinf) _, div_mul_cancel₀ _ hKne]
  have hC0ge : ((q : ℚ) + 1) * Iinf * γ ≤
      ((q : ℚ) + 1) * Iinf * w15Pi (Svar.erase p) M.factorization - 2 * (q : ℚ) := by
    have h := mul_le_mul_of_nonneg_left
      (show γ ≤ w15Pi (Svar.erase p) M.factorization - (1 - δ) by linarith) (le_of_lt hKpos)
    have heq : ((q : ℚ) + 1) * Iinf * (w15Pi (Svar.erase p) M.factorization - (1 - δ)) =
        ((q : ℚ) + 1) * Iinf * w15Pi (Svar.erase p) M.factorization - 2 * (q : ℚ) := by
      rw [mul_sub, hthr_eq]
    linarith [h, heq]
  have hσ : (sigma M : ℚ) = (M : ℚ) * I M := by
    have hM0 : (M : ℚ) ≠ 0 := by exact_mod_cast hMne
    unfold I
    field_simp
  have hEeq : ((q : ℚ) + 1) * (sigma M : ℚ) - 2 * (q : ℚ) * (M : ℚ) =
      (M : ℚ) * (((q : ℚ) + 1) * Iinf * w15Pi Svar M.factorization - 2 * (q : ℚ)) := by
    rw [hσ, hI]; ring
  have hbracket : (((q : ℚ) + 1) * Iinf * w15Pi (Svar.erase p) M.factorization -
        2 * (q : ℚ)) - (1 / (p : ℚ) ^ (M.factorization p + 1)) * (((q : ℚ) + 1) * Iinf) ≤
      ((q : ℚ) + 1) * Iinf * w15Pi Svar M.factorization - 2 * (q : ℚ) := by
    rw [hsplit]
    have hnonneg : (0 : ℚ) ≤ (1 / (p : ℚ) ^ (M.factorization p + 1)) *
        (((q : ℚ) + 1) * Iinf) := mul_nonneg ha_pos.le hKpos.le
    have hle : ((1 / (p : ℚ) ^ (M.factorization p + 1)) * (((q : ℚ) + 1) * Iinf)) *
        w15Pi (Svar.erase p) M.factorization ≤
        (1 / (p : ℚ) ^ (M.factorization p + 1)) * (((q : ℚ) + 1) * Iinf) := by
      have h := mul_le_mul_of_nonneg_left hPiE_le1 hnonneg
      simpa using h
    linarith [hle]
  have hMsplit : (M : ℚ) = (p : ℚ) ^ (M.factorization p) *
      (∏ i ∈ Sall.erase p, (i : ℚ) ^ (M.factorization i)) := by
    rw [hMprod, ← Finset.mul_prod_erase Sall _ hpAll]
  have hMrest_ge : (∏ i ∈ Sall.erase p, (i : ℚ) ^ (vmin i)) ≤
      ∏ i ∈ Sall.erase p, (i : ℚ) ^ (M.factorization i) := by
    apply Finset.prod_le_prod
    · intro i hi; positivity
    · intro i hi
      apply pow_le_pow_right₀
      · exact_mod_cast (show 1 ≤ i by have := h2le i (Finset.mem_of_mem_erase hi); omega)
      · exact hvmin i (Finset.mem_of_mem_erase hi)
  have hMrest_pos : (0 : ℚ) < ∏ i ∈ Sall.erase p, (i : ℚ) ^ (M.factorization i) :=
    Finset.prod_pos (fun i hi => pow_pos
      (by exact_mod_cast (show 0 < i by have := h2le i (Finset.mem_of_mem_erase hi); omega)) _)
  have hMrestMin_pos : (0 : ℚ) < ∏ i ∈ Sall.erase p, (i : ℚ) ^ (vmin i) :=
    Finset.prod_pos (fun i hi => pow_pos
      (by exact_mod_cast (show 0 < i by have := h2le i (Finset.mem_of_mem_erase hi); omega)) _)
  have hC0pos : (0 : ℚ) < ((q : ℚ) + 1) * Iinf * w15Pi (Svar.erase p) M.factorization -
      2 * (q : ℚ) := lt_of_lt_of_le (mul_pos hKpos hγ) hC0ge
  have hMa2 : ((p : ℚ) ^ (M.factorization p) *
        (∏ i ∈ Sall.erase p, (i : ℚ) ^ (M.factorization i))) *
      (1 / (p : ℚ) ^ (M.factorization p + 1)) =
      (∏ i ∈ Sall.erase p, (i : ℚ) ^ (M.factorization i)) / (p : ℚ) := by
    have h1 : (p : ℚ) ^ (M.factorization p) ≠ 0 := pow_ne_zero _ hp0.ne'
    rw [pow_succ]
    field_simp
  have hstep : (M : ℚ) * ((((q : ℚ) + 1) * Iinf * w15Pi (Svar.erase p) M.factorization -
        2 * (q : ℚ)) - (1 / (p : ℚ) ^ (M.factorization p + 1)) *
        (((q : ℚ) + 1) * Iinf)) ≤ (K0 : ℚ) := by
    have hmul := mul_le_mul_of_nonneg_left hbracket (show (0 : ℚ) ≤ (M : ℚ) by positivity)
    rw [← hEeq] at hmul
    linarith [hmul, hE26]
  have hkey : ((p : ℚ) ^ (M.factorization p) *
        (∏ i ∈ Sall.erase p, (i : ℚ) ^ (M.factorization i))) *
      (((q : ℚ) + 1) * Iinf * w15Pi (Svar.erase p) M.factorization - 2 * (q : ℚ)) ≤
      (K0 : ℚ) + ((∏ i ∈ Sall.erase p, (i : ℚ) ^ (M.factorization i)) / (p : ℚ)) *
        (((q : ℚ) + 1) * Iinf) := by
    rw [hMsplit] at hstep
    have hexpand : ((p : ℚ) ^ (M.factorization p) *
          (∏ i ∈ Sall.erase p, (i : ℚ) ^ (M.factorization i))) *
        ((((q : ℚ) + 1) * Iinf * w15Pi (Svar.erase p) M.factorization - 2 * (q : ℚ)) -
          (1 / (p : ℚ) ^ (M.factorization p + 1)) * (((q : ℚ) + 1) * Iinf)) =
        ((p : ℚ) ^ (M.factorization p) *
          (∏ i ∈ Sall.erase p, (i : ℚ) ^ (M.factorization i))) *
          (((q : ℚ) + 1) * Iinf * w15Pi (Svar.erase p) M.factorization - 2 * (q : ℚ)) -
          ((∏ i ∈ Sall.erase p, (i : ℚ) ^ (M.factorization i)) / (p : ℚ)) *
            (((q : ℚ) + 1) * Iinf) := by
      linear_combination (-(((q : ℚ) + 1) * Iinf)) * hMa2
    linarith [hstep, hexpand]
  have hnum_nonneg : (0 : ℚ) ≤ (K0 : ℚ) / (∏ i ∈ Sall.erase p, (i : ℚ) ^ (vmin i)) +
      ((q : ℚ) + 1) * Iinf / (p : ℚ) :=
    add_nonneg (div_nonneg (by positivity) hMrestMin_pos.le) (div_nonneg hKpos.le hp0.le)
  calc (p : ℚ) ^ (M.factorization p) =
        (((p : ℚ) ^ (M.factorization p) *
          (∏ i ∈ Sall.erase p, (i : ℚ) ^ (M.factorization i))) *
          (((q : ℚ) + 1) * Iinf * w15Pi (Svar.erase p) M.factorization - 2 * (q : ℚ))) /
          ((∏ i ∈ Sall.erase p, (i : ℚ) ^ (M.factorization i)) *
            (((q : ℚ) + 1) * Iinf * w15Pi (Svar.erase p) M.factorization - 2 * (q : ℚ))) := by
        rw [eq_div_iff (mul_ne_zero hMrest_pos.ne' hC0pos.ne')]
        ring
    _ ≤ ((K0 : ℚ) + ((∏ i ∈ Sall.erase p, (i : ℚ) ^ (M.factorization i)) / (p : ℚ)) *
          (((q : ℚ) + 1) * Iinf)) /
          ((∏ i ∈ Sall.erase p, (i : ℚ) ^ (M.factorization i)) *
            (((q : ℚ) + 1) * Iinf * w15Pi (Svar.erase p) M.factorization - 2 * (q : ℚ))) :=
        div_le_div_of_nonneg_right hkey (mul_pos hMrest_pos hC0pos).le
    _ = ((K0 : ℚ) / (∏ i ∈ Sall.erase p, (i : ℚ) ^ (M.factorization i)) +
          ((q : ℚ) + 1) * Iinf / (p : ℚ)) /
          (((q : ℚ) + 1) * Iinf * w15Pi (Svar.erase p) M.factorization - 2 * (q : ℚ)) := by
        field_simp [hMrest_pos.ne', hC0pos.ne', hp0.ne']
    _ ≤ ((K0 : ℚ) / (∏ i ∈ Sall.erase p, (i : ℚ) ^ (vmin i)) +
          ((q : ℚ) + 1) * Iinf / (p : ℚ)) /
          (((q : ℚ) + 1) * Iinf * w15Pi (Svar.erase p) M.factorization - 2 * (q : ℚ)) := by
        apply div_le_div_of_nonneg_right _ hC0pos.le
        have h26 := div_le_div_of_nonneg_left (show (0 : ℚ) ≤ (K0 : ℚ) by positivity) hMrestMin_pos hMrest_ge
        linarith [h26]
    _ ≤ ((K0 : ℚ) / (∏ i ∈ Sall.erase p, (i : ℚ) ^ (vmin i)) +
          ((q : ℚ) + 1) * Iinf / (p : ℚ)) / (((q : ℚ) + 1) * Iinf * γ) :=
        div_le_div_of_nonneg_left hnum_nonneg (mul_pos hKpos hγ) hC0ge



theorem w18_combo_false {M' q : ℕ} {Sall : Finset ℕ} {Iinf δ : ℚ} {γf : ℕ → ℚ}
    {LBf capf : ℕ → ℕ} {MOf SOf : (ℕ → ℕ) → ℕ}
    (hq : q.Prime) (hqM' : ¬ q ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = Sall)
    (hSprime : ∀ p ∈ Sall, p.Prime)
    (hI : I M' = Iinf * w15Pi Sall M'.factorization)
    (hMprod : (M' : ℚ) = ∏ i ∈ Sall, (i : ℚ) ^ (M'.factorization i))
    (hvmin : ∀ i ∈ Sall, 1 ≤ M'.factorization i)
    (hIinf : 0 < Iinf)
    (hδ : δ = 1 - (2 * (q : ℚ)) / (((q : ℚ) + 1) * Iinf))
    (hγpos : ∀ p ∈ Sall, 0 < γf p)
    (hgap : ∀ p ∈ Sall, ∀ e : ℕ → ℕ, (∀ i ∈ Sall.erase p, 1 ≤ e i) →
      w15Pi (Sall.erase p) e ≤ 1 - δ ∨ 1 - δ + γf p ≤ w15Pi (Sall.erase p) e)
    (hLBle : ∀ p ∈ Sall, ∀ v : ℕ, 1 ≤ v → v < LBf p → δ < 1 / (p : ℚ) ^ (v + 1))
    (hcaplt : ∀ p ∈ Sall, M'.factorization p ≤ capf p ∨
      (52 / (∏ i ∈ Sall.erase p, (i : ℚ) ^ ((fun _ : ℕ => 1) i)) +
        ((q : ℚ) + 1) * Iinf / (p : ℚ)) / (((q : ℚ) + 1) * Iinf * γf p) <
        (p : ℚ) ^ (capf p + 1))
    (hE0 : 0 ≤ ((q : ℚ) + 1) * (sigma M' : ℚ) - 2 * (q : ℚ) * (M' : ℚ))
    (hE52 : ((q : ℚ) + 1) * (sigma M' : ℚ) - 2 * (q : ℚ) * (M' : ℚ) ≤ 52)
    (hbig : 100000000 < q * M')
    (hMOf : MOf M'.factorization = M') (hSeq : SOf M'.factorization = sigma M')
    (hgrid : ∀ e : ℕ → ℕ, (∀ p ∈ Sall, LBf p ≤ e p ∧ e p ≤ capf p) →
      (q + 1) * SOf e < 2 * q * MOf e ∨ 52 + 2 * q * MOf e < (q + 1) * SOf e ∨
        q * MOf e ≤ 100000000) : False := by
  have hq1 : (0 : ℚ) < (q : ℚ) + 1 := by positivity
  have hM'pos : (0 : ℚ) < (M' : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hM'0
  have hEpos : (2 * (q : ℚ)) / ((q : ℚ) + 1) ≤ I M' := by
    unfold I
    rw [div_le_div_iff₀ hq1 hM'pos]
    linarith [hE0]
  have hthr : 1 - δ = (2 * (q : ℚ)) / (((q : ℚ) + 1) * Iinf) := by rw [hδ]; ring
  have hPiGe : 1 - δ ≤ w15Pi Sall M'.factorization := by
    rw [hthr, div_le_iff₀ (mul_pos hq1 hIinf)]
    rw [hI] at hEpos
    have h2 := (div_le_iff₀ hq1).mp hEpos
    calc (2 : ℚ) * (q : ℚ) ≤ (Iinf * w15Pi Sall M'.factorization) * ((q : ℚ) + 1) := h2
      _ = w15Pi Sall M'.factorization * (((q : ℚ) + 1) * Iinf) := by ring
  have hLBexp : ∀ p ∈ Sall, LBf p ≤ M'.factorization p := by
    intro p hp
    by_contra hc
    push Not at hc
    have haδ : δ < 1 / (p : ℚ) ^ (M'.factorization p + 1) :=
      hLBle p hp (M'.factorization p) (hvmin p hp) hc
    have hsplit := w15Pi_erase (S := Sall) (e := M'.factorization) hp
    have hle1 : w15Pi (Sall.erase p) M'.factorization ≤ 1 :=
      w15Pi_le_one (fun i hi => (hSprime i (Finset.mem_of_mem_erase hi)).two_le)
    have hnn : (0 : ℚ) ≤ 1 - 1 / (p : ℚ) ^ (M'.factorization p + 1) := by
      have h := w15_a_le_one (hSprime p hp).two_le (M'.factorization p)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hle1 hnn
    have hle2 : (1 - 1 / (p : ℚ) ^ (M'.factorization p + 1)) *
        w15Pi (Sall.erase p) M'.factorization ≤
        1 - 1 / (p : ℚ) ^ (M'.factorization p + 1) := by
      simpa using hmul
    rw [← hsplit] at hle2
    linarith [hPiGe, hle2, haδ]
  have hcapexp : ∀ p ∈ Sall, M'.factorization p ≤ capf p := by
    intro p hp
    rcases hcaplt p hp with hle | hlt
    · exact hle
    · by_contra hc
      push Not at hc
      have hcap := w18_cap_gen (K0 := 52) hq hqM' hM'0 hI hMprod
        (Finset.Subset.refl Sall) hp hp hIinf hδ hvmin
        (fun i hi => (hSprime i hi).two_le) (hgap p hp) (hγpos p hp) hEpos hE52
      have hpow : (p : ℚ) ^ (capf p + 1) ≤ (p : ℚ) ^ (M'.factorization p) :=
        pow_le_pow_right₀ (by exact_mod_cast (hSprime p hp).one_le) hc
      linarith [hcap, hpow, hlt]
  have hgrid' := hgrid M'.factorization (fun p hp => ⟨hLBexp p hp, hcapexp p hp⟩)
  rw [hMOf, hSeq] at hgrid'
  rcases hgrid' with h | h | h
  · have hQ : ((q : ℚ) + 1) * (sigma M' : ℚ) < 2 * (q : ℚ) * (M' : ℚ) := by
      exact_mod_cast h
    linarith [hE0, hQ]
  · have hQ : (52 : ℚ) + 2 * (q : ℚ) * (M' : ℚ) < ((q : ℚ) + 1) * (sigma M' : ℚ) := by
      exact_mod_cast h
    linarith [hE52, hQ]
  · omega

theorem w18_capLB_false {M' q p : ℕ} {Sall : Finset ℕ} {Iinf δ γ : ℚ} {LBp capp : ℕ}
    (hq : q.Prime) (hqM' : ¬ q ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = Sall)
    (hSprime : ∀ p ∈ Sall, p.Prime)
    (hI : I M' = Iinf * w15Pi Sall M'.factorization)
    (hMprod : (M' : ℚ) = ∏ i ∈ Sall, (i : ℚ) ^ (M'.factorization i))
    (hvmin : ∀ i ∈ Sall, 1 ≤ M'.factorization i)
    (hIinf : 0 < Iinf)
    (hδ : δ = 1 - (2 * (q : ℚ)) / (((q : ℚ) + 1) * Iinf))
    (hp : p ∈ Sall)
    (hγpos : 0 < γ)
    (hgap : ∀ e : ℕ → ℕ, (∀ i ∈ Sall.erase p, 1 ≤ e i) →
      w15Pi (Sall.erase p) e ≤ 1 - δ ∨ 1 - δ + γ ≤ w15Pi (Sall.erase p) e)
    (hLBle : ∀ v : ℕ, 1 ≤ v → v < LBp → δ < 1 / (p : ℚ) ^ (v + 1))
    (hcaplt : (52 / (∏ i ∈ Sall.erase p, (i : ℚ) ^ ((fun _ : ℕ => 1) i)) +
        ((q : ℚ) + 1) * Iinf / (p : ℚ)) / (((q : ℚ) + 1) * Iinf * γ) <
        (p : ℚ) ^ (capp + 1))
    (hcapLB : capp < LBp)
    (hE0 : 0 ≤ ((q : ℚ) + 1) * (sigma M' : ℚ) - 2 * (q : ℚ) * (M' : ℚ))
    (hE52 : ((q : ℚ) + 1) * (sigma M' : ℚ) - 2 * (q : ℚ) * (M' : ℚ) ≤ 52) :
    False := by
  have hq1 : (0 : ℚ) < (q : ℚ) + 1 := by positivity
  have hM'pos : (0 : ℚ) < (M' : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hM'0
  have hEpos : (2 * (q : ℚ)) / ((q : ℚ) + 1) ≤ I M' := by
    unfold I
    rw [div_le_div_iff₀ hq1 hM'pos]
    linarith [hE0]
  have hthr : 1 - δ = (2 * (q : ℚ)) / (((q : ℚ) + 1) * Iinf) := by rw [hδ]; ring
  have hPiGe : 1 - δ ≤ w15Pi Sall M'.factorization := by
    rw [hthr, div_le_iff₀ (mul_pos hq1 hIinf)]
    rw [hI] at hEpos
    have h2 := (div_le_iff₀ hq1).mp hEpos
    calc (2 : ℚ) * (q : ℚ) ≤ (Iinf * w15Pi Sall M'.factorization) * ((q : ℚ) + 1) := h2
      _ = w15Pi Sall M'.factorization * (((q : ℚ) + 1) * Iinf) := by ring
  have hLBexp : LBp ≤ M'.factorization p := by
    by_contra hc
    push Not at hc
    have haδ : δ < 1 / (p : ℚ) ^ (M'.factorization p + 1) :=
      hLBle (M'.factorization p) (hvmin p hp) hc
    have hsplit := w15Pi_erase (S := Sall) (e := M'.factorization) hp
    have hle1 : w15Pi (Sall.erase p) M'.factorization ≤ 1 :=
      w15Pi_le_one (fun i hi => (hSprime i (Finset.mem_of_mem_erase hi)).two_le)
    have hnn : (0 : ℚ) ≤ 1 - 1 / (p : ℚ) ^ (M'.factorization p + 1) := by
      have h := w15_a_le_one (hSprime p hp).two_le (M'.factorization p)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hle1 hnn
    have hle2 : (1 - 1 / (p : ℚ) ^ (M'.factorization p + 1)) *
        w15Pi (Sall.erase p) M'.factorization ≤
        1 - 1 / (p : ℚ) ^ (M'.factorization p + 1) := by
      simpa using hmul
    rw [← hsplit] at hle2
    linarith [hPiGe, hle2, haδ]
  have hcap := w18_cap_gen (K0 := 52) hq hqM' hM'0 hI hMprod
    (Finset.Subset.refl Sall) hp hp hIinf hδ hvmin
    (fun i hi => (hSprime i hi).two_le) hgap hγpos hEpos hE52
  have hcapexp : M'.factorization p ≤ capp := by
    by_contra hc
    push Not at hc
    have hpow : (p : ℚ) ^ (capp + 1) ≤ (p : ℚ) ^ (M'.factorization p) :=
      pow_le_pow_right₀ (by exact_mod_cast (hSprime p hp).one_le) hc
    linarith [hcap, hpow, hcaplt]
  omega


end Erdos470
